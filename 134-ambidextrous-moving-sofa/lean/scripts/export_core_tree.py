"""Generate replay of the contraction and splitting proof on the chosen physical turn."""

from pathlib import Path
import sys
from export_core_sources import walk


def lean_list(values):
    return "[" + ", ".join(map(str, values)) + "]"


def write(root, folder):
    rows, nodes, initial = walk(root)
    folder.mkdir(exist_ok=True, parents=True)
    byid = {n["event"]: n for n in nodes}
    assert sorted(byid) == list(range(286))
    pre = "\nnamespace AmbidextrousSofa.Radix.CoreTree\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 65536\n\n"
    end = "\nend AmbidextrousSofa.Radix.CoreTree\n"
    states = []
    for i, n in sorted(byid.items()):
        states.append(
            f"def s{i} : CoreSnapshot := "
            + lean_list(f"({a},{b})" for a, b in n["box"])
            + "\n"
        )
    states.extend(
        [
            "theorem initial_ok : ∀ i : Fin 30,initialEntry s0 i=true := by decide +kernel\n"
        ]
    )
    (folder.parent / "CoreStates.lean").write_text(
        "import AmbidextrousSofa.CoreInitial\n" + pre + "\n".join(states) + end
    )
    files = {}
    tree_proof = []
    for i, n in sorted(byid.items(), reverse=True):
        tag = n["tag"]
        file = f"Batch{i // 5:02}"
        parts = []
        h = f"theorem impossible{i} {{ps z}} (w : CoreWitness ps z) (hs : within (coreSnap s{i}) (coreValues (coreColumn ps z))) : False := by\n"
        if tag == "split":
            k, c = n["key"], f"({n['cut']})"
            a, b = n["left"], n["right"]
            parts.extend(
                [
                    f"theorem left{i} : coreAdvance s{i} s{a} [⟨{k},1,{c}⟩]=true := by decide +kernel\n",
                    f"theorem right{i} : coreAdvance s{i} s{b} [⟨{k},-1,{c}⟩]=true := by decide +kernel\n",
                ]
            )
            h += f"  rcases coreSplit hs {k} {c} left{i} right{i} with hl | hr\n  · exact impossible{a} w hl\n  · exact impossible{b} w hr\n"
        else:
            refs = n["refs"]
            assert len(dict(refs)) == len(refs)
            mask = sum(1 << j for j, _ in refs)
            parts.append(
                f"def event{i} : CoreEvent := ⟨\n  "
                + lean_list(k for j, k in refs)
                + f",\n  0x{mask:x}⟩\n"
            )
            parts.append(
                f"theorem rows{i} : event{i}.check physicalCatalog s{i}=true := by decide +kernel\n"
            )
            start, stop = n["fromIndex"], n["toIndex"]
            if tag == "end":
                parts.append(
                    f"theorem query{i} : goodCoreEnd event{i} {start}=true := by decide +kernel\n"
                )
                h += f"  exact coreFinish w physicalCatalog event{i} hs rows{i} {start} query{i}\n"
            else:
                nxt = n["next"]
                parts.append(
                    f"def ids{i} : List (Fin 9266) := "
                    + lean_list(range(start, stop))
                    + "\n"
                )
                parts.append(
                    f"theorem query{i} : ids{i}.all (goodCoreCut event{i})=true := by decide +kernel\n"
                )
                parts.append(
                    f"theorem progress{i} : coreAdvance s{i} s{nxt} (ids{i}.map coreCut)=true := by decide +kernel\n"
                )
                h += f"  exact impossible{nxt} w (coreNext w physicalCatalog event{i} hs rows{i} ids{i} query{i} progress{i})\n"
        files.setdefault(file, []).append("\n".join(parts))
        tree_proof.append(h)
    query_folder = folder.parent / "CoreQueries"
    query_folder.mkdir(exist_ok=True, parents=True)
    for k, data in files.items():
        lines = "\n".join(reversed(data)).splitlines(keepends=True)
        queries = [v for v in lines if not v.startswith("theorem rows")]
        scopes = [v for v in lines if v.startswith("theorem rows")]
        (query_folder / f"{k}.lean").write_text(
            "import AmbidextrousSofa.CoreRun\nimport AmbidextrousSofa.CoreStates\n"
            + pre
            + "".join(queries)
            + end
        )
        (folder / f"{k}.lean").write_text(
            f"import AmbidextrousSofa.CoreQueries.{k}\nimport AmbidextrousSofa.CoreCatalog\n"
            + pre
            + "\n".join(scopes)
            + end
        )
    imports = "".join(
        f"import AmbidextrousSofa.CoreEvents.{f}\n" for f in sorted(files)
    )
    out = (
        imports
        + pre
        + "\n".join(tree_proof)
        + "\ntheorem no_core_witness {ps z} (w : CoreWitness ps z) : False :=\n  impossible0 w (initial_core_state w s0 initial_ok)\n"
        + end
    )
    (folder.parent / "CoreTree.lean").write_text(out)


if __name__ == "__main__":
    write(Path(sys.argv[1]), Path(sys.argv[2]))
