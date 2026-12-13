module

public import Minkowski50.Epstein
public import Minkowski50.Register

@[expose] public section

namespace Inhomogeneous.Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option linter.style.longLine false
def plan2 : Plan := ⟨0,0,0,[]⟩
theorem plan2_ok : Plan.ok 2 card2 plan2 = true := by decide +kernel
def plan3 : Plan := ⟨0,0,0,[]⟩
theorem plan3_ok : Plan.ok 3 card3 plan3 = true := by decide +kernel
def plan4 : Plan := ⟨0,0,0,[]⟩
theorem plan4_ok : Plan.ok 4 card4 plan4 = true := by decide +kernel
def plan5 : Plan := ⟨0,0,0,[]⟩
theorem plan5_ok : Plan.ok 5 card5 plan5 = true := by decide +kernel
def plan6 : Plan := ⟨0,0,0,[]⟩
theorem plan6_ok : Plan.ok 6 card6 plan6 = true := by decide +kernel
def plan7 : Plan := ⟨0,0,0,[]⟩
theorem plan7_ok : Plan.ok 7 card7 plan7 = true := by decide +kernel
def plan8 : Plan := ⟨0,0,0,[]⟩
theorem plan8_ok : Plan.ok 8 card8 plan8 = true := by decide +kernel
def plan9 : Plan := ⟨0,0,0,[]⟩
theorem plan9_ok : Plan.ok 9 card9 plan9 = true := by decide +kernel
def plan10 : Plan := ⟨0,0,0,[]⟩
theorem plan10_ok : Plan.ok 10 card10 plan10 = true := by decide +kernel
def plan11 : Plan := ⟨0,0,0,[]⟩
theorem plan11_ok : Plan.ok 11 card11 plan11 = true := by decide +kernel
def plan12 : Plan := ⟨0,0,0,[]⟩
theorem plan12_ok : Plan.ok 12 card12 plan12 = true := by decide +kernel
def plan13 : Plan := ⟨0,0,0,[]⟩
theorem plan13_ok : Plan.ok 13 card13 plan13 = true := by decide +kernel
def plan14 : Plan := ⟨0,0,0,[]⟩
theorem plan14_ok : Plan.ok 14 card14 plan14 = true := by decide +kernel
def plan15 : Plan := ⟨0,0,0,[]⟩
theorem plan15_ok : Plan.ok 15 card15 plan15 = true := by decide +kernel
def plan16 : Plan := ⟨0,0,0,[]⟩
theorem plan16_ok : Plan.ok 16 card16 plan16 = true := by decide +kernel
def plan17 : Plan := ⟨0,0,0,[]⟩
theorem plan17_ok : Plan.ok 17 card17 plan17 = true := by decide +kernel
def plan18 : Plan := ⟨0,0,0,[]⟩
theorem plan18_ok : Plan.ok 18 card18 plan18 = true := by decide +kernel
def plan19 : Plan := ⟨0,0,0,[]⟩
theorem plan19_ok : Plan.ok 19 card19 plan19 = true := by decide +kernel
def plan20 : Plan := ⟨0,0,0,[]⟩
theorem plan20_ok : Plan.ok 20 card20 plan20 = true := by decide +kernel
def plan21 : Plan := ⟨0,0,0,[]⟩
theorem plan21_ok : Plan.ok 21 card21 plan21 = true := by decide +kernel
def plan22 : Plan := ⟨15,75,2528,[⟨114,76,159284⟩,⟨130,95,40377⟩,⟨148,115,10043⟩,⟨169,138,2623⟩,⟨193,163,660⟩]⟩
theorem plan22_ok : Plan.ok 22 card22 plan22 = true := by decide +kernel
def plan23 : Plan := ⟨15,75,8170,[⟨114,76,239699⟩,⟨130,95,69415⟩,⟨148,115,19717⟩,⟨169,138,5881⟩,⟨193,163,1694⟩]⟩
theorem plan23_ok : Plan.ok 23 card23 plan23 = true := by decide +kernel
def plan24 : Plan := ⟨16,75,6087,[⟨114,76,359879⟩,⟨130,95,91602⟩,⟨148,115,22848⟩,⟨169,138,6006⟩,⟨193,163,1520⟩]⟩
theorem plan24_ok : Plan.ok 24 card24 plan24 = true := by decide +kernel
def plan25 : Plan := ⟨16,75,19574,[⟨114,76,539157⟩,⟨130,95,156744⟩,⟨148,115,44642⟩,⟨169,138,13402⟩,⟨193,163,3882⟩]⟩
theorem plan25_ok : Plan.ok 25 card25 plan25 = true := by decide +kernel
def plan26 : Plan := ⟨17,75,14464,[⟨114,76,806144⟩,⟨130,95,205952⟩,⟨148,115,51502⟩,⟨169,138,13626⟩,⟨193,163,3466⟩]⟩
theorem plan26_ok : Plan.ok 26 card26 plan26 = true := by decide +kernel
def plan27 : Plan := ⟨17,75,46322,[⟨114,76,1203122⟩,⟨130,95,351003⟩,⟨148,115,100214⟩,⟨169,138,30281⟩,⟨193,163,8820⟩]⟩
theorem plan27_ok : Plan.ok 27 card27 plan27 = true := by decide +kernel
def plan28 : Plan := ⟨18,75,33989,[⟨114,76,1792505⟩,⟨130,95,459479⟩,⟨148,115,115171⟩,⟨169,138,30667⟩,⟨193,163,7845⟩]⟩
theorem plan28_ok : Plan.ok 28 card28 plan28 = true := by decide +kernel
def plan29 : Plan := ⟨18,75,108452,[⟨114,76,2666330⟩,⟨130,95,780369⟩,⟨148,115,223304⟩,⟨169,138,67907⟩,⟨193,163,19892⟩]⟩
theorem plan29_ok : Plan.ok 29 card29 plan29 = true := by decide +kernel
def plan30 : Plan := ⟨19,75,79082,[⟨114,76,3960176⟩,⟨130,95,1018223⟩,⟨148,115,255779⟩,⟨169,138,68538⟩,⟨193,163,17632⟩]⟩
theorem plan30_ok : Plan.ok 30 card30 plan30 = true := by decide +kernel
def plan31 : Plan := ⟨19,75,251527,[⟨114,76,5873576⟩,⟨130,95,1724074⟩,⟨148,115,494381⟩,⟨169,138,151288⟩,⟨193,163,44566⟩]⟩
theorem plan31_ok : Plan.ok 31 card31 plan31 = true := by decide +kernel
def plan32 : Plan := ⟨20,75,182398,[⟨114,76,8699907⟩,⟨130,95,2243148⟩,⟨148,115,564622⟩,⟨169,138,152241⟩,⟨193,163,39385⟩]⟩
theorem plan32_ok : Plan.ok 32 card32 plan32 = true := by decide +kernel
def plan33 : Plan := ⟨20,75,578490,[⟨114,76,12870159⟩,⟨130,95,3787948⟩,⟨148,115,1088331⟩,⟨169,138,335112⟩,⟨193,163,99269⟩]⟩
theorem plan33_ok : Plan.ok 33 card33 plan33 = true := by decide +kernel
def plan34 : Plan := ⟨21,75,417430,[⟨114,76,19016958⟩,⟨130,95,4915944⟩,⟨148,115,1239741⟩,⟨169,138,336336⟩,⟨193,163,87494⟩]⟩
theorem plan34_ok : Plan.ok 34 card34 plan34 = true := by decide +kernel
def plan35 : Plan := ⟨21,75,1320578,[⟨114,76,28068162⟩,⟨130,95,8281623⟩,⟨148,115,2383811⟩,⟨169,138,738509⟩,⟨193,163,219980⟩]⟩
theorem plan35_ok : Plan.ok 35 card35 plan35 = true := by decide +kernel
def plan36 : Plan := ⟨22,75,948677,[⟨114,76,41383617⟩,⟨130,95,10723523⟩,⟨148,115,2709183⟩,⟨169,138,739471⟩,⟨193,163,193428⟩]⟩
theorem plan36_ok : Plan.ok 36 card36 plan36 = true := by decide +kernel
def plan37 : Plan := ⟨22,75,2994474,[⟨114,76,60954839⟩,⟨130,95,18026747⟩,⟨148,115,5197919⟩,⟨169,138,1620096⟩,⟨193,163,485236⟩]⟩
theorem plan37_ok : Plan.ok 37 card37 plan37 = true := by decide +kernel
def plan38 : Plan := ⟨23,75,2142524,[⟨114,76,89696419⟩,⟨130,95,23294788⟩,⟨148,115,5895162⟩,⟨169,138,1618799⟩,⟨193,163,425762⟩]⟩
theorem plan38_ok : Plan.ok 38 card38 plan38 = true := by decide +kernel
def plan39 : Plan := ⟨23,75,6749139,[⟨114,76,131871054⟩,⟨130,95,39084309⟩,⟨148,115,11288400⟩,⟨169,138,3539535⟩,⟨193,163,1065927⟩]⟩
theorem plan39_ok : Plan.ok 39 card39 plan39 = true := by decide +kernel
def plan40 : Plan := ⟨24,75,4811308,[⟨114,76,193709146⟩,⟨130,95,50413722⟩,⟨148,115,12778693⟩,⟨169,138,3530004⟩,⟨193,163,933492⟩]⟩
theorem plan40_ok : Plan.ok 40 card40 plan40 = true := by decide +kernel
def plan41 : Plan := ⟨24,75,15128332,[⟨114,76,284311571⟩,⟨130,95,84437526⟩,⟨148,115,24425878⟩,⟨169,138,7704519⟩,⟨193,163,2332821⟩]⟩
theorem plan41_ok : Plan.ok 41 card41 plan41 = true := by decide +kernel
def plan42 : Plan := ⟨25,76,10748636,[⟨114,76,416964402⟩,⟨130,95,108732743⟩,⟨148,115,27603733⟩,⟨169,138,7670585⟩,⟨193,163,2039445⟩]⟩
theorem plan42_ok : Plan.ok 42 card42 plan42 = true := by decide +kernel
def plan43 : Plan := ⟨25,76,33741115,[⟨114,76,611052661⟩,⟨130,95,181827104⟩,⟨148,115,52677981⟩,⟨169,138,16714270⟩,⟨193,163,5088213⟩]⟩
theorem plan43_ok : Plan.ok 43 card43 plan43 = true := by decide +kernel
def plan44 : Plan := ⟨26,76,23899555,[⟨114,76,894844751⟩,⟨130,95,233789926⟩,⟨148,115,59439612⟩,⟨169,138,16614647⟩,⟨193,163,4441307⟩]⟩
theorem plan44_ok : Plan.ok 44 card44 plan44 = true := by decide +kernel
def plan45 : Plan := ⟨26,76,74909616,[⟨114,76,1309541933⟩,⟨130,95,390386832⟩,⟨148,115,113265078⟩,⟨169,138,36149387⟩,⟨193,163,11063936⟩]⟩
theorem plan45_ok : Plan.ok 45 card45 plan45 = true := by decide +kernel
def plan46 : Plan := ⟨27,77,52910526,[⟨114,76,1915165067⟩,⟨130,95,501256862⟩,⟨148,115,127623094⟩,⟨169,138,35882576⟩,⟨193,163,9643375⟩]⟩
theorem plan46_ok : Plan.ok 46 card46 plan46 = true := by decide +kernel
def plan47 : Plan := ⟨27,77,165610145,[⟨114,76,2799108679⟩,⟨130,95,835897275⟩,⟨148,115,249448260⟩,⟨169,138,77964828⟩,⟨193,163,23989902⟩]⟩
theorem plan47_ok : Plan.ok 47 card47 plan47 = true := by decide +kernel
def plan48 : Plan := ⟨28,77,116670045,[⟨114,76,4088566003⟩,⟨130,95,1071926351⟩,⟨148,115,273294834⟩,⟨169,138,77287878⟩,⟨193,163,20882058⟩]⟩
theorem plan48_ok : Plan.ok 48 card48 plan48 = true := by decide +kernel
def plan49 : Plan := ⟨28,78,364711995,[⟨114,76,5968569752⟩,⟨130,95,1785363365⟩,⟨148,115,558778056⟩,⟨169,138,167717992⟩,⟨193,163,51882591⟩]⟩
theorem plan49_ok : Plan.ok 49 card49 plan49 = true := by decide +kernel
def plan50 : Plan := ⟨29,78,256314845,[⟨114,76,8708177040⟩,⟨130,95,2286802497⟩,⟨148,115,583812991⟩,⟨169,138,166060848⟩,⟨193,163,45106324⟩]⟩
theorem plan50_ok : Plan.ok 50 card50 plan50 = true := by decide +kernel
def plans : ℕ → Plan
 | 2 => plan2
 | 3 => plan3
 | 4 => plan4
 | 5 => plan5
 | 6 => plan6
 | 7 => plan7
 | 8 => plan8
 | 9 => plan9
 | 10 => plan10
 | 11 => plan11
 | 12 => plan12
 | 13 => plan13
 | 14 => plan14
 | 15 => plan15
 | 16 => plan16
 | 17 => plan17
 | 18 => plan18
 | 19 => plan19
 | 20 => plan20
 | 21 => plan21
 | 22 => plan22
 | 23 => plan23
 | 24 => plan24
 | 25 => plan25
 | 26 => plan26
 | 27 => plan27
 | 28 => plan28
 | 29 => plan29
 | 30 => plan30
 | 31 => plan31
 | 32 => plan32
 | 33 => plan33
 | 34 => plan34
 | 35 => plan35
 | 36 => plan36
 | 37 => plan37
 | 38 => plan38
 | 39 => plan39
 | 40 => plan40
 | 41 => plan41
 | 42 => plan42
 | 43 => plan43
 | 44 => plan44
 | 45 => plan45
 | 46 => plan46
 | 47 => plan47
 | 48 => plan48
 | 49 => plan49
 | 50 => plan50
 | _ => plan2

theorem spectralCertificate : ∀ d, 1 < d → d ≤ 50 → (plans d).ok d (cards d) = true := by
  intro d hd hd'
  interval_cases d
  · exact plan2_ok
  · exact plan3_ok
  · exact plan4_ok
  · exact plan5_ok
  · exact plan6_ok
  · exact plan7_ok
  · exact plan8_ok
  · exact plan9_ok
  · exact plan10_ok
  · exact plan11_ok
  · exact plan12_ok
  · exact plan13_ok
  · exact plan14_ok
  · exact plan15_ok
  · exact plan16_ok
  · exact plan17_ok
  · exact plan18_ok
  · exact plan19_ok
  · exact plan20_ok
  · exact plan21_ok
  · exact plan22_ok
  · exact plan23_ok
  · exact plan24_ok
  · exact plan25_ok
  · exact plan26_ok
  · exact plan27_ok
  · exact plan28_ok
  · exact plan29_ok
  · exact plan30_ok
  · exact plan31_ok
  · exact plan32_ok
  · exact plan33_ok
  · exact plan34_ok
  · exact plan35_ok
  · exact plan36_ok
  · exact plan37_ok
  · exact plan38_ok
  · exact plan39_ok
  · exact plan40_ok
  · exact plan41_ok
  · exact plan42_ok
  · exact plan43_ok
  · exact plan44_ok
  · exact plan45_ok
  · exact plan46_ok
  · exact plan47_ok
  · exact plan48_ok
  · exact plan49_ok
  · exact plan50_ok
end Inhomogeneous.Cert
