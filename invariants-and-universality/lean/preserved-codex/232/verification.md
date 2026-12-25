# Original verification of §2.3.2

Lean 4.35.0, Lean commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and pinned Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

All seven listed sources have successful original trust-zero, warning-as-error compilation and separate targeted stock kernel replay. The first four were checked in the retained bounded-rank stage. The original native-check stage resolved that stage's missing named imports without changing `IU232Native` and checked it against `IU232Ranks` and the actual public `IU743RelativeTupleCodes`. The finite-support receiver then used the actual §2.1.1 imports. The final module used the unchanged receiver and the actual §2.3.1 `IU231IdealReadings`; it has no assumed least-support callback.

| Preserved source | Bytes | Exact SHA-256 |
| --- | ---: | --- |
| [IU232Laws.lean](src/IU232Laws.lean) | 8942 | `e75534a2a3f1c4256cfc5e1a697f85c23be6da7b71963ef94839ebbb5c96cdbc` |
| [IU232Lists.lean](src/IU232Lists.lean) | 6307 | `8744d1274ca2fd58d1839de2e0b48685d8daea36f379807d8ecc5ecf74d31491` |
| [IU232Sections.lean](src/IU232Sections.lean) | 9992 | `b2d3ac04f65593aa3207f7c7820d1f092910a9ab0d2c819608cfefc528e00cb0` |
| [IU232Ranks.lean](src/IU232Ranks.lean) | 10733 | `7e9c743781bd1053076badbcbbc3ef246baa4006389543d098c3385461349833` |
| [IU232Native.lean](src/IU232Native.lean) | 3998 | `1228defec4748a22b036069e0be058b4695e93fd36fff93d2226603092ed5659` |
| [IU232ActualFiniteSupport.lean](src/IU232ActualFiniteSupport.lean) | 6595 | `ceb42a8672126df2ab508a038da6637b3d9cbd2dbfd090258f0dd08c046e60fc` |
| [IU232ActualBorelMasks.lean](src/IU232ActualBorelMasks.lean) | 8714 | `c924f0012306c6821d6250de557f4f4ce0f05ae9f40adcef00575471c3e7aae2` |

## Final and supporting original evidence

The final compilation used `lean --trust=0 -j1 -DwarningAsError=true`, followed by `leanchecker -v IU232ActualBorelMasks`. Both returned exit 0 with empty stderr. All three terminal heads use only `propext`, `Classical.choice`, and `Quot.sound`. The strict and separate kernel checks of the native consumer and actual finite-support receiver likewise exited 0. Exact original stdout bytes:

| Output | SHA-256 |
| --- | --- |
| [IU232ActualFiniteSupport.compiler.stdout](receipts/IU232ActualFiniteSupport.compiler.stdout) | `53950f3b21a8071bbb03b8fccb7d459e7ed3184835328785b60b799389a1b078` |
| [IU232ActualFiniteSupport.kernel.stdout](receipts/IU232ActualFiniteSupport.kernel.stdout) | `a6ebbfe9cfbf3c79fec1dae34ce4ddc86e889687ad96ad4ff43d2125b5a4a7ce` |
| [IU232ActualBorelMasks.compiler.stdout](receipts/IU232ActualBorelMasks.compiler.stdout) | `5c5dc1a0a17b38fa5a02cd3a085cbc6698ee725872499520cd1bca19ff97d37c` |
| [IU232ActualBorelMasks.kernel.stdout](receipts/IU232ActualBorelMasks.kernel.stdout) | `4bb27be803ed2ba10e3bcb8df83b073119dedc51c1b3cae2f6855f36ff11a94f` |
| [IU232Native.compiler.stdout](receipts/IU232Native.compiler.stdout) | `6cb873bdac67441835f6a2b8015be140dcfcc169a0c6d1ba3aac2dc05f4d8ccf` |
| [IU232Native.kernel.stdout](receipts/IU232Native.kernel.stdout) | `723631eca0ffbac8b2f3e45126085709e132df233a0081588599b5b63d8710b5` |

The final checked object SHA-256 was `22e85852a62484f0949d9133d9b6548cb1af3f72554198bcbaeb22d8725909fd`. Its two actual direct input objects were `IU232ActualFiniteSupport` (`497682e14cd5cb25d01be8589b01d80a078fa37a484c671130339596c885d5a8`) and `IU231IdealReadings` (`536f27e5ab3b0c6fe9b47105d9c3eecf4755ac1fb980725c5a01f63732b95ef3`). No compiled objects are distributed.

The [source order](source-order.tsv) is independently reconstructed from public source paths and original import pins; it is not the producer's workspace manifest byte for byte. It preserves the selected single category edition and reuses the already-published §2.1.1 and §2.3.1 source files. The original verification records 112 retained book sources, 23 additional §2.1.1 sources materialized using that category edition, and six additional §2.3.1 sources. No compilation or stock kernel replay was performed for this publication.
