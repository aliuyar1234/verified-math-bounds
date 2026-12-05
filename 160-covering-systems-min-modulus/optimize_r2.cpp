// Concurrent exact coordinate search. Each child runs the complete native
// certificate on its trial schedule. Use a smaller smooth enumeration limit
// for faster exploratory runs, then verify the accepted witness independently.
#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <fcntl.h>
#include <filesystem>
#include <fstream>
#include <future>
#include <iostream>
#include <limits>
#include <spawn.h>
#include <stdexcept>
#include <string>
#include <sys/wait.h>
#include <unistd.h>
#include <vector>
namespace fs = std::filesystem;
using Schedule = std::vector<std::pair<int, int>>;
using Score = unsigned long long;
struct Trial {
  int coordinate, cap;
  Score value;
};
void save(const fs::path &path, const Schedule &s) {
  std::ofstream out(path);
  for (auto [p, a] : s)
    out << p << ' ' << a << '\n';
  if (!out)
    throw std::runtime_error("cannot write witness");
}
Score objective(const fs::path &exe, const fs::path &dir, const Schedule &s,
                const std::string &k, const std::string &limit, int tag) {
  auto witness = dir / (std::to_string(tag) + ".schedule");
  auto log = dir / (std::to_string(tag) + ".log");
  save(witness, s);
  std::vector<std::string> args{exe.string(), k, "23", "10000000", limit};
  std::vector<std::string> env{"R2_SCHEDULE=" + witness.string(),
                               "TMPDIR=" + dir.string()};
  std::vector<char *> av, ev;
  for (auto &a : args)
    av.push_back(a.data());
  for (auto &e : env)
    ev.push_back(e.data());
  av.push_back(nullptr);
  ev.push_back(nullptr);
  posix_spawn_file_actions_t actions;
  posix_spawn_file_actions_init(&actions);
  posix_spawn_file_actions_addopen(&actions, STDOUT_FILENO, log.c_str(),
                                   O_WRONLY | O_CREAT | O_TRUNC, 0600);
  pid_t pid;
  int err =
      posix_spawn(&pid, exe.c_str(), &actions, nullptr, av.data(), ev.data());
  posix_spawn_file_actions_destroy(&actions);
  if (err)
    throw std::runtime_error("cannot start certificate");
  int status = 0;
  if (waitpid(pid, &status, 0) < 0 || !WIFEXITED(status) ||
      WEXITSTATUS(status) > 1)
    throw std::runtime_error("trial failed; inspect " + log.string());
  std::ifstream in(log);
  std::string key;
  Score v;
  while (in >> key >> v)
    if (key == "total")
      return v;
  throw std::runtime_error("missing certificate total");
}
int main(int argc, char **argv) {
  if (argc != 10) {
    std::cerr << "usage: optimize_r2 CERTIFIER INPUT OUTPUT K LIMIT "
                 "FIRST_PRIME LAST_PRIME DELTA_STEP JOBS\n";
    return 2;
  }
  fs::path exe = fs::absolute(argv[1]), out = fs::absolute(argv[3]);
  if (fs::exists(out))
    throw std::runtime_error("choose a new output file");
  Schedule best;
  std::ifstream in(argv[2]);
  int p, a;
  while (in >> p >> a)
    best.emplace_back(p, a);
  if (best.empty())
    throw std::runtime_error("missing starting schedule");
  int first = std::stoi(argv[6]), last = std::stoi(argv[7]),
      step = std::stoi(argv[8]), jobs = std::stoi(argv[9]);
  if (step < 1 || jobs < 2 || jobs > 32)
    throw std::runtime_error("invalid search parameters");
  auto dir = fs::absolute(".r2-opt-" + std::to_string(getpid()));
  if (!fs::create_directory(dir))
    throw std::runtime_error("temporary directory already exists");
  const std::string k = argv[4], limit = argv[5];
  Score current = objective(exe, dir, best, k, limit, 0);
  int serial = 1;
  for (size_t i = 0; i < best.size();) {
    std::vector<std::future<Trial>> futures;
    while (i < best.size() &&
           (futures.empty() || int(futures.size()) + 2 <= jobs)) {
      size_t coordinate = i++;
      auto [q, old] = best[coordinate];
      if (q < first || q > last)
        continue;
      for (int cap : {std::max(0, old - step), std::min(5000, old + step)})
        if (cap != old) {
          Schedule s = best;
          s[coordinate].second = cap;
          int tag = serial++;
          futures.push_back(std::async(std::launch::async, [=, &dir, &exe] {
            return Trial{int(coordinate), cap,
                         objective(exe, dir, s, k, limit, tag)};
          }));
        }
    }
    Trial winner{-1, 0, current};
    for (auto &f : futures) {
      auto t = f.get();
      if (t.value < winner.value)
        winner = t;
    }
    if (winner.coordinate >= 0) {
      best[winner.coordinate].second = winner.cap;
      current = winner.value;
      std::cout << best[winner.coordinate].first << ' ' << winner.cap << ' '
                << current << std::endl;
    }
  }
  save(out, best);
  fs::remove_all(dir);
  std::cout << "total " << current << '\n';
}
