#pragma once
#include <atomic>
#include <exception>
#include <mutex>
#include <thread>
// Workers write separate output cells. The caller sums them in fixed order.
template <class Work> void parallel_r4(size_t n, Work work) {
  std::atomic<size_t> next{0};
  std::atomic<bool> stop{false};
  std::mutex guard;
  std::exception_ptr error;
  auto run = [&] {
    try {
      while (!stop.load()) {
        size_t i = next.fetch_add(1);
        if (i >= n)
          return;
        work(i);
      }
    } catch (...) {
      std::lock_guard lock(guard);
      if (!error)
        error = std::current_exception();
      stop = true;
    }
  };
  std::vector<std::jthread> pool;
  for (size_t i = 0; i < std::min<size_t>(12, n); i++)
    pool.emplace_back(run);
  for (auto &t : pool)
    t.join();
  if (error)
    std::rethrow_exception(error);
}
