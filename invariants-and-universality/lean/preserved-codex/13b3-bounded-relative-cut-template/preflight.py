import csv, hashlib, re, tarfile
from pathlib import Path
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()
def read(p):return Path(p).read_bytes()
def digest(p):return sha(read(p))
def req(p,h):assert digest(p)==h,p
pins={
'../skolem/SHA256SUMS':'3bcb22c4383b3dff388d56f49cd3568ad65259d3e7af1efa399d70531c1bf63b',
'../skolem/evidence/strict.log':'d96ec7c3e5bb54e0b6ff74eabd9107fedd10521c53265e0195271936a02843c2',
'../skolem/evidence/kernel.log':'e04b0f1bf0aa12b5ead80eaa865adf5db1cccd2715180ddf0cf3f971919d11c5',
'../skolem/evidence/audit.log':'42960b292807736dec2446c8f06703e528c92b04dc64e593c0a6027ab375314b',
'../skolem/evidence/ordered.tsv':'d5bd835617fb065e871158c2801c2b97f511270855180066fe44e55d21545fd6',
'../tail/SHA256SUMS':'d2e370fc17bc5caea358a88e1b617f4af6aa816973cbf20d31973b378f178bbb',
'../tail/evidence/strict.log':'9ec62945bf49c0265936b4e6b4554962003fd0cdbdfb92391ef563f804f57f16',
'../tail/evidence/kernel.log':'6cbecdcfe470829e30074a8db2d300cfcda6a4cedd69af3d4c00162bffd3d0fb',
'../tail/evidence/audit.log':'e422d1980c865ae387ca1f800c6112863d81d1ce000cc29ab892acfad912d546',
'../tail/evidence/ordered.tsv':'164d2a87877defeacdd0b320b8c928acca7b6c796e02f2075ead96a5d69ff7fb',
'../interpreted/SHA256SUMS':'12de31265a0b316d1693ebcb90ddc0e569c6d385ff7e7ec4fc6bed456f9c1034',
'../interpreted/evidence/strict.log':'c094a2a599bf62794cbd1e94d29ca8364b8231f9e65683842bc132b6abce5ae8',
'../interpreted/evidence/kernel.log':'7f940bba83f3e245fc1548cd61a50015c0e66fcd80ca7a09caad198b7b8e644c',
'../interpreted/evidence/audit.log':'6b66ac1d04d05b02b85517df1b0405bad00e44bc8183d54e024ab3e00492167d',
'../interpreted/evidence/ordered.tsv':'35b2050eef101a96b878e79e3dc7629c8c1248960018a9947718d58da3137204',
'../class/SHA256SUMS':'d61fe677f39940e2c5058ab6f7c5663bb7b87a6b0fbc2364a2616bd3b699f93e',
'../class/evidence/strict.log':'a15f2b457a05686af18b12f70d0cd34324bd34c3e278a414a192b3a8ea908a8d',
'../class/evidence/kernel.log':'d5b75024b16508975d05d5b9b59fe529421da7e1dbe32798d1fd8801987f65b1',
'../class/evidence/audit.log':'5c201db82d8493ea45e0be2b89c5e6e634a1538a0f49de2e29b8649cf95a257d',
'../class/evidence/ordered.tsv':'0b2c8f6b8b5fdda7d1485cdfdbd1e87ad5f34f6acd0d5e190c3420c3839f4b38',
'../pHistory/SHA256SUMS':'dcad1fc2c110b98d1b8443797ddedd04bf05276e7d956ff16460c7be547146bf',
'../pHistory/evidence/strict.log':'8f0c8577d2af0b4a234653589451c50fd5c19317999155020e6af53379f33551',
'../pHistory/evidence/kernel.log':'070dc8de2e8bd7589851d56b7101985a75a6949da40186f2ae1c0f3b577718dc',
'../pHistory/evidence/audit.log':'de3e249506e870c2d3e2e402284a43dbca4b70eb781c01c4bbe0daeb1788743c',
'../pHistory/evidence/ordered.tsv':'0801dfe8652a77a39642d0df7f2ff52d457bc2751a5ce691265b2b6d1cad5a86',
'../family/SHA256SUMS':'e442e0f647964fc2052c9712ff3beb94c57f8d0b351304e0e12f4aed3141295d',
'../family/evidence/strict.log':'47948e0ad89a95cbf76e6ea8d9c7862e5ddca87a7eef06db7a87d0f3c6532809',
'../family/evidence/kernel.log':'e1723a8a3d98d9a841f83a22989d4b7477ff99a49581206ea599de47ee27a56e',
'../family/evidence/audit.log':'312adfd2db9450067424988e27f8b4d15a3ffbf0aa76e251469bd121e3a70830',
'../family/evidence/ordered.tsv':'d3767e745bfbf6b0dd7afad37ce869c5577d43c87a630247c12a4f644a25dc68',
'../param/SHA256SUMS':'0c6b24aeeedf1e8fedc67967e1d2eff9b910b39cd948974f4b50705c1ccba759',
'../param/evidence/strict.log':'a57bacf41efd23542e5680d0ac547a0723757801ca1b16c0708d7c796af5f83d',
'../param/evidence/kernel.log':'3c5b821b4998b7e2ef6336cf965b87b457325bbc75d88f0afa7f291590df80e4',
'../param/evidence/audit.log':'c112624795b61bb03a4a112e1c160d0cdd89ff34fb806fdf51a60d60f1aa8674',
'../param/evidence/ordered.tsv':'729f5afffecb69615b07302b88e96560d3c2baee15e07d62fbd8a3bc7f9d824b',
'../dual/SHA256SUMS':'beb95e824e7b2dadc58de165d32188b99ea2896b0c300c4009c15167cf8d8522',
'../dual/evidence/strict.log':'b36f63ee7c3eb5fc4969f353663db357e210446d65232b1eee4ee6944e829a93',
'../dual/evidence/kernel.log':'5aab0f3bcf4f3a932b58cc6412889f204549c79001420c54804da2d713424b6d',
'../dual/evidence/audit.log':'d88cfe15c5477a5dfbb6dcfa939246fe051304adf51f02f0f449ec31b2013e30',
'../dual/evidence/ordered.tsv':'f912a734ff25deb018fdfd4dab06882532987827bcf61030d9491f5bfe9641a5',
'../width/SHA256SUMS':'7cdadb04fb671b29f78599982bc3378fd32a77de3edc1fab86ee54b3470703bd',
'../width/evidence/strict.log':'8a0d469896aea563e3ff8ffbb26fa0550721a25ecfd1b504da40b0696d9025c0',
'../width/evidence/kernel.log':'fd0497e8294b39f06aed7389658ae6267fa7551a65f0c4282552f1d3fad3538e',
'../width/evidence/audit.log':'8a141191fb3f90782c2e29b9d90b8da50c7584ee07fb70a68d6f0cddcdb7c0f0',
'../width/evidence/ordered.tsv':'7b536b734cb2a7e50c125bc2dd79cc42179f40861619081023d5b97c8cc74d9f',
'../addresses/SHA256SUMS':'738b9555230d624fc23c594e72ca3a152d98c41e9d5e40dc44fae29b563772d3',
'../addresses/evidence/strict.log':'406f9b714141147fc2dd06316e71b644d55e67b385a7d2afbeda279692df5168',
'../addresses/evidence/kernel.log':'9b21db98a9cf8a6918ad019eea381a1110c7ee9993af1ebc19e3ff433eff21b6',
'../addresses/evidence/audit.log':'ee13e6936614213c2254ff865a7d8ce601c1ed4a0cd10c011561f389d307a170',
'../addresses/evidence/ordered.tsv':'916786d2b0db889474cdc87b159e1de7d283925d706a36dc9bde1d4474aa35a1',
'../multiplication/SHA256SUMS':'7ca0ed178b74b84d1c9a663eb0e7acd7620f676fb2a0530c69b745af122a367a',
'../multiplication/evidence/strict.log':'e2c9bdf65b7559f2103ea29b01e83458cbb9edb5976a4d5e9ee0976846fdf0f2',
'../multiplication/evidence/kernel.log':'145e920aa75bac91e7fff3a92959e1160d3944d14d06216161b1c5558af1a268',
'../multiplication/evidence/audit.log':'c496ab4265fb4e6f19b5bff1a14831925934d6470c54b994f07bfc76a14eed9b',
'../multiplication/evidence/ordered.tsv':'3509fa3cb886265442a385883e54225a316f78f53976ca9b641863f69036fe82',
'../SHA256SUMS':'ebe474d75ae843b9c22e5475d09d160b0daf98fd6e448d25a43ede5883a140db',
'../inside/SHA256SUMS':'670ae09b2431f09f864ec06b8e0d475d98a787b258633fabaffdd114430aeb2f',
'../history/SHA256SUMS':'0eca7f09b3525d56871326addaf654748c0c4d5ab867cec42cbf67b7b8814d83',
'../orders/SHA256SUMS':'b0069d726e6eb49339ca3bfbbe0705080d666fb8311bd58b7446520feb8e4fd8',
'../addition/SHA256SUMS':'f43a21091e54b7ec74ac3cade7155bedee2729d5dfdc678709ef89b53c262f88',
'../addition/evidence/ordered.tsv':'1dd2666f385383f2e7ffbf44f2294faf1aec89bf361b0cedac8b8fa86ae42de3',
'../addition/evidence/strict.log':'064e67ffa1335ab44eae2ece0301b313cf9cdc19e01743ab0fcd5b7070aed664',
'../addition/evidence/kernel.log':'e8ccadf96dcffc00c91427a48015a8fbca2a1c94a1095db69d811380f04ee4cc',
'../addition/evidence/audit.log':'a505db3310e32b8ca01d9532de2347406d93f6fce8ed022cd8434ebd7f2bcee6'}
for p,h in pins.items():
 req(p,h)
 if p.endswith('SHA256SUMS'):
  for line in read(p).decode().splitlines():
   v,f=line.split('  ',1)
   req(Path(p).parent/f,v)
rows=list(csv.DictReader(Path('../skolem/evidence/ordered.tsv').open(),delimiter='\t'))
assert len(rows)==25
mods=[]
for k,r in enumerate(rows):
 for t in ('source','object'):
  if not r[t].startswith('../'):r[t]='../skolem/'+r[t]
 src=read(r['source'])
 assert (len(src),sha(src),blob(src))==(int(r['bytes']),r['sha256'],r['git'])
 req(r['object'],r['object_sha256'])
 book=re.findall(r'^import (IU\w+)',src.decode(),re.M)
 assert ','.join(book)==r['book_imports'] and all(m in mods for m in book)
 if k>=7:assert book==[mods[-1]]
 mods.append(r['module'])
assert rows[-13]['git']=='440101361b7de704068381527d4a84de9ed3c7a2'
assert rows[-12]['git']=='10bc1246e9a8442ab2b6b3175fb143a99169f56d'
assert rows[-12]['sha256']=='d32d1c35eae1a1d878ee28b05d184334ce67bf8654bf6454bbb7c28206619b71'
assert rows[-12]['object_sha256']=='cb8e5b8ff3a5cf00626c04f11bb6e7cbdda4f66954cc24e62eabf3a831f239ad'
assert rows[-11]['git']=='9a085e1c0f1558822274c3e4857be58af946adff'
assert rows[-11]['sha256']=='b31a926051142436912027fb6d1332abea6091463629534dd9667ac14aa0a3a4'
assert rows[-11]['object_sha256']=='a2a8648a4ab8747d4b2114b9fdf7d4f4964a391d0202da3a2504798ad808e8d6'
assert rows[-10]['git']=='894a0a3ce09457eaa03964a2fce29b7deb19914e'
assert rows[-10]['sha256']=='e2a1a4f198312b6aacbd4867af07922694e12181efddf5edcc18e6ce93fb1c43'
assert rows[-10]['object_sha256']=='2a521a43f75f94b6f8c9769ce1eafcb06500da0a21972019776f6aa4d3d76b77'
assert rows[-9]['git']=='50ceefc7f885a9879023cd65e4a98c8597a5fc63'
assert rows[-9]['sha256']=='c099793998065a5df327cd75911b1054597ad2c8d4a8d9e90400815b60b57c77'
assert rows[-9]['object_sha256']=='62ad2563858cee9ad0053d1ff5b48faf2195f3a474129d7f3ac0e7d6e40ee6ad'
assert rows[-8]['git']=='534ee53813a93650ebbf261ccd80fcf61533d9ef'
assert rows[-8]['sha256']=='a167a6ab67456745f27cb1e9e795073a5acdf8f5df9630f6d910c3f2bc2e047f'
assert rows[-8]['object_sha256']=='fdfcce8d2436ef4b607cf486cf1ce708756069f522a47c000bb57262b0eda8fd'
assert rows[-7]['git']=='70a66e634117be23fd1e0ef452345d8b56e067f8'
assert rows[-7]['sha256']=='0a9dda51bf5c49d69caad1aac525ac413b0deb1fa01b12bda246df2c924619f5'
assert rows[-7]['object_sha256']=='0ac6a95e22639f31ab894cb128944b83b27b62ba5fa626998e65f16a41cc3aea'
assert rows[-6]['git']=='d8f364a45a99e07212acad04508e1c229fb09780'
assert rows[-6]['sha256']=='a21ccfe51f37926ab58d8febd68bd839c9c602eff48a6ea3c2b48e32d4755431'
assert rows[-6]['object_sha256']=='3e43b2605221c8a48addbf54bcc54bc10c7fe65e7575d9b7bda474c54c30fee8'
assert rows[7]['git']=='19fb8cf924b39e4aa973e09020fccc642eb9dcf9'
assert rows[7]['object_sha256']=='52a0a5f6534e177f84b9d36c780872f321e284296d4fdcaa649eed06b91674ff'
assert rows[-5]['git']=='fa02884899a645e38a0f941d9544b21b97b8eb8d'
assert rows[-5]['sha256']=='c51b2b0c1833109132d9e6b2e575b5802c30d2d1df4dba9aa361315f717ba3b3'
assert rows[-5]['object_sha256']=='c23c4ad300acdf96dc686ce7e4acb9c1b85f072012ddac4d094f2b23c56f6c3e'
assert rows[-4]['git']=='453646cbb2d0fa9709b4bedf0d1ceb252111fd01'
assert rows[-4]['sha256']=='852cb79c8a1914ecb91c1778cc44d1231138be4a6c049f508023e2b6b98ba376'
assert rows[-4]['object_sha256']=='106e1ff6746193ecbcc09e011ce33f4c5ab8cd68005e944cc2b4edbe682ddc6b'
assert rows[-3]['git']=='8452c727fee15f529d080d09b4d04b08a3ecf4ed'
assert rows[-3]['sha256']=='6c89269037229aee26b3be7cf7e749554fa6413f3459a0d24d11ff5461a26f7c'
assert rows[-3]['object_sha256']=='430a917d6567be7261e08c5d861c9cc168fd28fcf53d1cde3ca6e0d66d130862'
assert rows[-2]['git']=='22749ca469eebc126b70a644db8fe71fd7a53245'
assert rows[-2]['sha256']=='521a8d5d1e86c64c6531024f012938db9ddfe4f7415398f4b3a2195480b04c6a'
assert rows[-2]['object_sha256']=='935930f270027098df31897d7e5444687ced3b2f518cbaa425a00f4602ea8544'
assert rows[-1]['git']=='df66ca66be8e783d6ea86da32103248664e5c9b0'
assert rows[-1]['sha256']=='c9f331715347c1ade60623cf375e50ed95e453e889232291a155258b87c4b78a'
assert rows[-1]['object_sha256']=='2f52ecee0621b4c6fe7536e1cbd66f5b66c6cc4b26ecc386f2e12044575bb945'
# Previously checked immutable paths and newly verified public direct import.
public=[
('IUActualIndiscernibleTermWellFounded', '6df9185decc5ad7d27ce523d12ce2dcc3dd72566', 'shalunov/math@6942d50582e4eff0cf241a90741c523e02d4bcdc:invariants-and-universality/lean/preserved-codex/13b4-internal-indiscernibles/src/IUActualIndiscernibleTermWellFounded.lean'),
('IUActualIndiscernibleNamedBoundReadback', 'dcaebc7d7646f909809c2095f9ee8426eff55526', 'shalunov/math@6942d50582e4eff0cf241a90741c523e02d4bcdc:invariants-and-universality/lean/preserved-codex/13b4-internal-indiscernibles/src/IUActualIndiscernibleNamedBoundReadback.lean'),
('IUActualIndiscernibleTransitiveCollapse', '39e24380b213189dba1d2ee8f428b633d021f17d', 'shalunov/math@6942d50582e4eff0cf241a90741c523e02d4bcdc:invariants-and-universality/lean/preserved-codex/13b4-internal-indiscernibles/src/IUActualIndiscernibleTransitiveCollapse.lean'),
('IUActualIndiscernibleRelativeHulls', '3f7e0b07163c1b6f32f728a471cd7a7f227759e0', 'shalunov/math@6942d50582e4eff0cf241a90741c523e02d4bcdc:invariants-and-universality/lean/preserved-codex/13b4-internal-indiscernibles/src/IUActualIndiscernibleRelativeHulls.lean'),
('IUActualRelativeLevelSchemas', '49cc4d480353f93fc9c29e61dcf8bfc5de89071f', 'shalunov/math@bfc144638a0eadf2e2deeb583d5885e1dcbe5ed0:invariants-and-universality/lean/preserved-codex/13b3-relative-level-schemas/src/IUActualRelativeLevelSchemas.lean'),
('IUActualIndiscernibleInternalTests', 'afc699bdb4541aad11fb5dbdfc943166df758337', 'shalunov/math@6942d50582e4eff0cf241a90741c523e02d4bcdc:invariants-and-universality/lean/preserved-codex/13b4-internal-indiscernibles/src/IUActualIndiscernibleInternalTests.lean'),
('IUActualRelativeInternalDef', 'dc09b77f6a53eac022308efff08428d9cdbadd60', 'shalunov/math@50d95ed968c34124f82255e3e76b0da5ddddcee0:invariants-and-universality/lean/preserved-codex/13b3-intrinsic-relative-def/src/IUActualRelativeInternalDef.lean'),
('IUActualRelativeBoundedHistory', '19fb8cf924b39e4aa973e09020fccc642eb9dcf9', 'shalunov/math@9ebc62255c7a109d890869daf6647680d58971f2:invariants-and-universality/lean/preserved-codex/13b3-bounded-relative-history/src/IUActualRelativeBoundedHistory.lean'),
('IUActualRelativeLevelGraph', '07f3733382f3660200988eea09b9d88a0ddaaea8', 'shalunov/math@dcfa27954929e6133665b091ec40cdb03ecb01d3:invariants-and-universality/lean/preserved-codex/13b3-coherent-relative-order/src/IUActualRelativeLevelGraph.lean'),
('IUActualRelativeSyntaxNumbers', '399b9c6d83a5e642f6f7e2299e3e5d415bfe51e2', 'shalunov/math@dcfa27954929e6133665b091ec40cdb03ecb01d3:invariants-and-universality/lean/preserved-codex/13b3-coherent-relative-order/src/IUActualRelativeSyntaxNumbers.lean'),
('IUActualRelativeLeastDescriptions', '8588c4e83437bd02ce55c11a6e6a9dc632a340ca', 'shalunov/math@dcfa27954929e6133665b091ec40cdb03ecb01d3:invariants-and-universality/lean/preserved-codex/13b3-coherent-relative-order/src/IUActualRelativeLeastDescriptions.lean'),
('IUActualRelativeOrderCuts', 'b81e0efbd759beed9214dde8035b25961b3a601f', 'shalunov/math@dcfa27954929e6133665b091ec40cdb03ecb01d3:invariants-and-universality/lean/preserved-codex/13b3-coherent-relative-order/src/IUActualRelativeOrderCuts.lean'),
('IUActualRelativeCoherentOrder', '440101361b7de704068381527d4a84de9ed3c7a2', 'shalunov/math@dcfa27954929e6133665b091ec40cdb03ecb01d3:invariants-and-universality/lean/preserved-codex/13b3-coherent-relative-order/src/IUActualRelativeCoherentOrder.lean'),
('IUActualRelativeOrdinalAddition', '10bc1246e9a8442ab2b6b3175fb143a99169f56d', 'shalunov/math@767683409ca31790251085fee435ed1f439578a3:invariants-and-universality/lean/preserved-codex/13b3-relative-ordinal-addition/src/IUActualRelativeOrdinalAddition.lean'),
('IUActualRelativeOrdinalMultiplication', '9a085e1c0f1558822274c3e4857be58af946adff', 'shalunov/math@b1d1d5ca2b1299b14a833c3990d6a50625b83e45:invariants-and-universality/lean/preserved-codex/13b3-relative-ordinal-multiplication/src/IUActualRelativeOrdinalMultiplication.lean'),
('IUActualRelativeAddressTrack', '894a0a3ce09457eaa03964a2fce29b7deb19914e', 'shalunov/math@1f3b5922a98ff4b552102639df169d521d3bae38:invariants-and-universality/lean/preserved-codex/13b3-relative-bounded-address-track/src/IUActualRelativeAddressTrack.lean'),
('IUActualRelativeTrackWidth', '50ceefc7f885a9879023cd65e4a98c8597a5fc63', 'shalunov/math@96f40bf0474f9db341a576d6939d36a461b0c2d8:invariants-and-universality/lean/preserved-codex/13b3-relative-single-track-width/src/IUActualRelativeTrackWidth.lean'),
('IUActualRelativeTwoTracks', '534ee53813a93650ebbf261ccd80fcf61533d9ef', 'shalunov/math@dcfa27954929e6133665b091ec40cdb03ecb01d3:invariants-and-universality/lean/preserved-codex/13b3-relative-two-track-parity/src/IUActualRelativeTwoTracks.lean'),
('IUActualRelativePredicateTruth','70a66e634117be23fd1e0ef452345d8b56e067f8','shalunov/math@fd17149a99f78c8a33f69e62b09d94262126e138:invariants-and-universality/lean/preserved-codex/13b3-relative-predicate-truth/src/IUActualRelativePredicateTruth.lean'),
('IUActualRelativeDefFamily','d8f364a45a99e07212acad04508e1c229fb09780','shalunov/math@ebfbf1aad945cf66fd2b36161db070db08126c53:invariants-and-universality/lean/preserved-codex/13b3-relative-def-family/src/IUActualRelativeDefFamily.lean'),
('IUActualRelativePredicateHistory','fa02884899a645e38a0f941d9544b21b97b8eb8d','shalunov/math@11cd87e904fa6bb0fc6bb03a235f9206fd6d0648:invariants-and-universality/lean/preserved-codex/13b3-relative-predicate-history/src/IUActualRelativePredicateHistory.lean'),
('IUActualRelativePredicateClass','453646cbb2d0fa9709b4bedf0d1ceb252111fd01','shalunov/math@b2f10801e8501e10b3ceee9792b30002679d6f7e:invariants-and-universality/lean/preserved-codex/13b3-relative-predicate-class/src/IUActualRelativePredicateClass.lean'),
('IUActualRelativeInterpretedCut','8452c727fee15f529d080d09b4d04b08a3ecf4ed','shalunov/math@46e48d0472daa14c393ad42e6d186b1cdf1920f9:invariants-and-universality/lean/preserved-codex/13b3-relative-interpreted-cut/src/IUActualRelativeInterpretedCut.lean'),
('IUActualRelativeInterpretedTail','22749ca469eebc126b70a644db8fe71fd7a53245','shalunov/math@b3df3c6d7c5d60b0d4afee15648300e2cbe824fe:invariants-and-universality/lean/preserved-codex/13b3-relative-interpreted-tail/src/IUActualRelativeInterpretedTail.lean'),
('IUActualRelativeSamePointSkolem','df66ca66be8e783d6ea86da32103248664e5c9b0','shalunov/math@f2a98717278b505298a77e9e37b5b60eb26efd42:invariants-and-universality/lean/preserved-codex/13b3-relative-same-point-skolem/src/IUActualRelativeSamePointSkolem.lean'),
 ]
for r,(module,git,origin) in zip(rows,public,strict=True):
 assert (r['module'],r['git'])==(module,git)
 if r['origin'].startswith('shalunov/'): assert origin==r['origin']
 r['origin']=origin
print('Verified 25 frozen sources and objects, sixteen original checkpoint indexes and arithmetic, track, predicate, family, history, class, interpretation, tail and Skolem receipts')
math='56a005855ea17e0b0958f73ec801ae140b0a1679'
with tarfile.open('original-workspace/proof/mathlib.tar.gz') as t:
 top=t.next().name
 assert top=='mathlib4-'+math
 print('Mathlib archive',top)
 name='Mathlib/ModelTheory/Semantics.lean'
 data=read('original-workspace/proof/mathlib/'+name)
 assert t.extractfile(top+'/'+name).read()==data
 print(name,blob(data),sha(data))
assert read('original-workspace/proof/mathlib/lean-toolchain').decode().strip()=='leanprover/lean4:v4.35.0'
for k in range(len(rows)):print(rows[k]['module'],rows[k]['git'],rows[k]['sha256'],rows[k]['object_sha256'])

