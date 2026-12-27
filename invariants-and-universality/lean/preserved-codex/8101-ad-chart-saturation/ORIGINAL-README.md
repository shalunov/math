# §8.10.1 · Borel charts and finite saturation under AD

This packet proves part of the ZF + AD argument in “Finite detection on measure and category quotients”. The numbered theorem remains open on this reading. See SCOPE.md for the precise boundary and source crosswalk. The ordinary endpoint is unchanged.

The final import is IU8101Boxes. Its closure contains 22 new modules in src, four unchanged modules in frozen/src and 98 public modules in public. Only stock Lean is needed beyond those files. The environment was Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. There are no Mathlib imports. The graph includes every transitively imported stock source by path and digest.

## Evidence

* final/pins.tsv and final/toolchain.log record the manuscript, public source revision and toolchain.
* final/new-sources.tsv gives the ordered new sources, Git blob IDs and SHA-256 digests. final/public.tsv records repository paths at immutable revisions. Entries without an archive path are scope references only.
* final/dependencies.tsv orders all 2,498 import headers by dependency, with SHA-256 of each source. final/checks.tsv binds all 124 project entries to their sources, object digests and compiler evidence. The 96 objects reached through LN8111Enumeration agree byte for byte by digest with provenance/8111/SOURCE-DELIVERY.tsv.
* The original four local modules and 20 imports were reused from the checked predecessor whose ZIP SHA-256 is 86fff999bf902f06612f5f6ed8d0b9a8a841975788352275f969e424df2b3d95. frozen contains the unchanged local sources, original manifests and receipts. Paths inside those historical manifests refer to that earlier packet. Shared public source bytes occur once at public. The current final/checks.tsv gives paths in this packet. Only 78 missing public objects were built to load the imports.
* final/logs contains the original strict compiler and independent leanchecker receipts for each new module. Successful checks use trust zero, warnings as errors and disabled autoImplicit. No compiled objects are included.
* audit contains the independent Lean audit sources. Kernel, KernelSection and KernelBoxes re-submit each new theorem body and type under a fresh name to the kernel. The three groups cover the first 18 modules through IU8101Windows, IU8101Sections, and the last three modules through IU8101Boxes. Their raw outputs record 244 successful theorem checks. The corresponding axiom scans inspect all 339 declarations, reject unsafe declarations or added axioms, and list direct dependencies. Sixteen have no axioms and 323 use only propext, Classical.choice and Quot.sound. These are metatheory axioms of Lean. Internal selections require actual model objects.
* ChoiceFootprint and FailureFootprint scan all reachable constants of five named endpoints, rejecting IU8111.DC, IU8111.dc_choice and the original DC-bound enumeration theorem. The raw outputs include the actual reachable choice constants and the size of each closure.

## Integrity

After extraction, run `python3 verify.py` for offline checks. The script also accepts `--zip FILE`, `--git-dir BARE_REPOSITORY` containing both pinned public revisions and `--lean-src PATH` pointing to the distribution's src/lean. It verifies receipts without recompilation. SHA256SUMS covers all members except itself.

For an independent source build on Lean 4.35.0, work in the order of final/checks.tsv with a single empty output directory prepended to LEAN_PATH. In each file's parent directory use the compiler flags recorded in its receipt and direct the module's .olean into that directory of outputs. Each check used the module's basename as the source argument. After the relevant modules are available, the commands recorded in final for the audit files can be run at the packet root. Their historical absolute paths point to the original object directories.
