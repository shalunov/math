import IU4102LogicalStageRaw
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

structure LogicalAddressPlan (w a C Base Sym Paths : V) : Prop where
  base : fam Base (fun i => i ∈ a ∧ void i)
  symbols : fam Sym (fun i => i ∈ a ∧ ∃ j, succ j i)
  paths : fam Paths (fun i => i ∈ a ∧ lim i)
  baseTypes : ∀ i f, val Base i f → graph f (el w) (fun x => graph x (el w) Bits)
  symbolTypes : ∀ i f, val Sym i f → RankedRoster w C i f
  pathTypes : ∀ i f, val Paths i f → graph f (el w) (fun path => maps path w w)

def CausalSuccessor (w a L W C E A G K M P Sym i R raw out : V) : Prop :=
  ∃ j p slots prev g h d, succ j i ∧ val P i p ∧ val Sym i slots ∧ val R j prev ∧
    val G j g ∧ val K j h ∧ val A j d ∧ LogicalStageRaw w a L W E i j slots prev raw ∧
    AddressedRoster w C i j M p R raw prev g h d out

def causalSuccessorF (w a L W C E A G K M P Sym i R raw out : Nat) : F :=
  ex <| ex <| ex <| ex <| ex <| ex <| ex <| both (succF 6 (i+7)) <|
    both (valF (P+7) (i+7) 5) <| both (valF (Sym+7) (i+7) 4) <|
    both (valF (R+7) 6 3) <| both (valF (G+7) 6 2) <| both (valF (K+7) 6 1) <|
    both (valF (A+7) 6 0) <| both (logicalStageRawF (w+7) (a+7) (L+7) (W+7) (E+7) (i+7) 6 4 3 (raw+7))
      (addressedRosterF (w+7) (C+7) (i+7) 6 (M+7) 5 (R+7) (raw+7) 3 2 1 0 (out+7))

theorem causalSuccessorS (s : Nat → V) (w a L W C E A G K M P Sym i R raw out : Nat) :
    sat (causalSuccessorF w a L W C E A G K M P Sym i R raw out) s ↔ CausalSuccessor
      (s w) (s a) (s L) (s W) (s C) (s E) (s A) (s G) (s K) (s M) (s P) (s Sym)
      (s i) (s R) (s raw) (s out) := by
  simp only [causalSuccessorF,CausalSuccessor,exS,andS,succS,valS,logicalStageRawS,addressedRosterS,push]

def CausalPlacementValue (w a L W C E A G K M P Base Sym Paths i R raw out : V) : Prop :=
  (i = a ∧ val A i raw ∧ ConstantRead w raw out) ∨
    (i ∈ a ∧ ((void i ∧ val Base i raw ∧ raw = out) ∨
      CausalSuccessor w a L W C E A G K M P Sym i R raw out ∨
      (lim i ∧ val Paths i raw ∧ AddressLimitRoster w C L W R i raw out)))

def causalPlacementValueF (w a L W C E A G K M P Base Sym Paths i R raw out : Nat) : F :=
  alt (both (.eq i a) (both (valF A i raw) (constantReadF w raw out))) <|
    both (.mem i a) <| alt (both (voidF i) (both (valF Base i raw) (.eq raw out))) <|
      alt (causalSuccessorF w a L W C E A G K M P Sym i R raw out)
        (both (limF i) (both (valF Paths i raw) (addressLimitRosterF w C L W R i raw out)))

theorem causalPlacementValueS (s : Nat → V) (w a L W C E A G K M P Base Sym Paths i R raw out : Nat) :
    sat (causalPlacementValueF w a L W C E A G K M P Base Sym Paths i R raw out) s ↔
      CausalPlacementValue (s w) (s a) (s L) (s W) (s C) (s E) (s A) (s G) (s K) (s M)
        (s P) (s Base) (s Sym) (s Paths) (s i) (s R) (s raw) (s out) := by
  simp only [causalPlacementValueF,CausalPlacementValue,orS,andS,sat,valS,constantReadS,voidS,
    causalSuccessorS,limS,addressLimitRosterS]

theorem causalSuccessorTotal (H : ZF V)
    {w a L W C E Q A G K M P Base Sym Paths i j R : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (space : SpacedLadders w a L) (word : PhysicalWordBijections w a L W)
    (layout : RawAddressLayout w a L W P) (logical : LogicalAddressPlan w a C Base Sym Paths)
    (ia : i ∈ a) (sj : succ j i) (hR : fam R (el i)) (pre : ∀ j f, val R j f → RankedRoster w C j f)
    (hA : fam A (fun j => le j a)) (tA : ∀ j x, val A j x → row C j x)
    (hG : fam G (fun j => le j a)) (hK : fam K (fun j => le j a))
    (tag : ∀ j g h, val G j g → val K j h → BinaryRankTags C E j g h)
    (hM : fam M (LiftRecord C a)) (eM : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z) :
    ∃ D f, graph D (el w) (fun S => sub S w) ∧ RankedRoster w C i f ∧
      ∀ D' f', CausalSuccessor w a L W C E A G K M P Sym i R D' f' ↔ D' = D ∧ f' = f := by
  have ji := succMem sj
  have ja : le j a := .inl (ha.1 i ia j ji)
  obtain ⟨p,ip⟩ := total layout.parents (x := i) ⟨ia,j,sj⟩
  obtain ⟨S,iS⟩ := total logical.symbols (x := i) ⟨ia,j,sj⟩
  obtain ⟨v,jv⟩ := total hR ji
  obtain ⟨g,jg⟩ := total hG ja
  obtain ⟨h,jh⟩ := total hK ja
  obtain ⟨d,jd⟩ := total hA ja
  obtain ⟨D,gD,eD⟩ := actualLogicalStageRaw (E := E) (prev := v) H hw lad space word ia sj (logical.symbolTypes i S iS)
  obtain ⟨f,ef⟩ := actualAddressedRoster H hw ha lad tw hA tA hM eM (.inl ia) sj
    (layout.plan i j p ip sj) hR pre gD (pre j v jv) (tag j g h jg jh) (tA j d jd)
  have pr := ((ef f).mpr rfl).1
  refine ⟨D,f,gD,pr,fun D' f' => ⟨?_,fun ⟨e,e'⟩ =>
    ⟨j,p,S,v,g,h,d,sj,ip,iS,jv,jg,jh,jd,(eD D').mpr e,e.symm ▸ (ef f').mpr e'⟩⟩⟩
  rintro ⟨j',p',S',v',g',h',d',s',ip',iS',jv',jg',jh',jd',st,ar⟩
  have e := succUniq H s' sj
  subst j'
  have e := unique layout.parents ip' ip
  have eS := unique logical.symbols iS' iS
  have ev := unique hR jv' jv
  have eg := unique hG jg' jg
  have eh := unique hK jh' jh
  have ed := unique hA jd' jd
  subst p'; subst S'; subst v'; subst g'; subst h'; subst d'
  have e := (eD D').mp st
  subst D'
  exact ⟨rfl,(ef f').mp ar⟩

/-- The one true stage simultaneously produces both raw payload
and the evaluated roster, reading only earlier evaluated rows.
This removes circular dependence between the occurrence masks
at successor ranks and the complete raw diagram. -/
theorem causalPlacementValueTotal (H : ZF V)
    {w a L W C E Q A G K M P Base Sym Paths i R : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (space : SpacedLadders w a L) (word : PhysicalWordBijections w a L W)
    (layout : RawAddressLayout w a L W P) (logical : LogicalAddressPlan w a C Base Sym Paths)
    (ia : le i a) (hR : fam R (el i)) (pre : ∀ j f, val R j f → RankedRoster w C j f)
    (hA : fam A (fun j => le j a)) (tA : ∀ j x, val A j x → row C j x)
    (hG : fam G (fun j => le j a)) (hK : fam K (fun j => le j a))
    (tag : ∀ j g h, val G j g → val K j h → BinaryRankTags C E j g h)
    (hM : fam M (LiftRecord C a)) (eM : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z) :
    ∃ D f, RankedRoster w C i f ∧ ∀ D' f',
      CausalPlacementValue w a L W C E A G K M P Base Sym Paths i R D' f' ↔ D' = D ∧ f' = f := by
  rcases ia with ia|ia
  · have no : i ≠ a := fun e => noSelfMem H a (e ▸ ia)
    by_cases vz : void i
    · obtain ⟨D,iD⟩ := total logical.base (x := i) ⟨ia,vz⟩
      have gD := retype (logical.baseTypes i D iD)
        (fun k x h => (zeroCode tw (.inl ia) vz).mpr (typed (logical.baseTypes i D iD) h).2)
      refine ⟨D,D,gD,fun D' f' => ⟨?_,fun ⟨e,e'⟩ => .inr ⟨ia,.inl ⟨vz,e.symm ▸ iD,e.trans e'.symm⟩⟩⟩⟩
      rintro (⟨e,_⟩|⟨_,⟨_,id',d⟩|⟨j,_,_,_,_,_,_,sj,_,_,_,_,_,_,_,_⟩|⟨li,_⟩⟩)
      · exact (no e).elim
      · have e := unique logical.base id' iD
        exact ⟨e,d.symm.trans e⟩
      · exact (vz j (succMem sj)).elim
      · exact (li.1 vz).elim
    by_cases s : ∃ j, succ j i
    · obtain ⟨j,sj⟩ := s
      obtain ⟨D,f,_,cf,ef⟩ := causalSuccessorTotal H hw ha lad tw space word layout logical ia sj
        hR pre hA tA hG hK tag hM eM
      refine ⟨D,f,cf,fun D' f' => ⟨?_,fun h => .inr ⟨ia,.inr (.inl ((ef D' f').mpr h))⟩⟩⟩
      rintro (⟨e,_⟩|⟨_,⟨zz,_⟩|t|⟨l,_⟩⟩)
      · exact (no e).elim
      · exact (vz zz).elim
      · exact (ef D' f').mp t
      · exact (l.2 ⟨j,sj⟩).elim
    · have li : lim i := ⟨vz,s⟩
      obtain ⟨D,iD⟩ := total logical.paths (x := i) ⟨ia,li⟩
      obtain ⟨f,ef⟩ := actualAddressLimitRoster H hw lad tw (.inl ia) li hR pre
        (layout.words i ia li) (layout.omegaSlots i ia li) (logical.pathTypes i D iD)
      refine ⟨D,f,((ef f).mpr rfl).1,fun D' f' => ⟨?_,fun ⟨e,e'⟩ =>
        .inr ⟨ia,.inr (.inr ⟨li,e.symm ▸ iD,e.symm ▸ (ef f').mpr e'⟩)⟩⟩⟩
      rintro (⟨e,_⟩|⟨_,⟨z,_⟩|⟨j,_,_,_,_,_,_,s',_,_,_,_,_,_,_,_⟩|⟨_,iD',ar⟩⟩)
      · exact (no e).elim
      · exact (vz z).elim
      · exact (s ⟨j,s'⟩).elim
      · have e := unique logical.paths iD' iD
        exact ⟨e,(ef f').mp (e ▸ ar)⟩
  · subst i
    obtain ⟨D,aD⟩ := total hA (show le a a from .inr rfl)
    obtain ⟨f,ef⟩ := constantReadExists H w D
    refine ⟨D,f,constantReadType ((ef f).mpr rfl) (tA a D aD),fun D' f' =>
      ⟨?_,fun ⟨e,e'⟩ => .inl ⟨rfl,e.symm ▸ aD,e.symm ▸ (ef f').mpr e'⟩⟩⟩
    rintro (⟨_,aD',cf⟩|⟨no,_⟩)
    · have e := unique hA aD' aD
      exact ⟨e,(ef f').mp (e ▸ cf)⟩
    · exact (noSelfMem H a no).elim

end IU4102.Native
