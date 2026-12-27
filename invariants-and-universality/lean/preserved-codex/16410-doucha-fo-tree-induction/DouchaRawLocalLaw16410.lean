import DouchaRawGeometry16410

/-! Literal first-order maximal components, residual factor and
neighbor tests. These are equivalent to the actual checked local laws. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 33000000
set_option maxRecDepth 12000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

def RawNonzero (M : ZFCModel.{0}) (flags z i : M.obj) : Prop :=
  ∃ c, M.atPair flags i c ∧ c ≠ z

theorem dRawNonzero (M : ZFCModel.{0}) (flags z i : Nat) :
    M.D (fun s => RawNonzero M (s flags) (s z) (s i)) := by
  unfold RawNonzero
  exact D.some ((D.atPair M (flags+1) (i+1) 0).both (D.equal M 0 (z+1)).neg)

theorem raw_nonzero_iff {n flags i : M.obj} (F : M.Map flags n M.two) (in' : M.mem i n) :
    RawNonzero M flags M.empty i ↔ M.app flags i ≠ M.empty := by
  constructor
  · rintro ⟨c,rc,h⟩
    exact fun e => h ((map_at F rc).symm.trans e)
  · exact fun h => ⟨_,(F.2 _ in').2,h⟩

def RawFactorArm (M : ZFCModel.{0}) (C w z N depth paths lo hi t : M.obj) : Prop :=
  ∀ i x, RawResidue M z N depth paths lo hi t i → M.atPair w i x → M.mem x C

theorem dRawFactorArm (M : ZFCModel.{0}) (C w z N depth paths lo hi t : Nat) :
    M.D (fun s => RawFactorArm M (s C) (s w) (s z) (s N) (s depth) (s paths) (s lo) (s hi) (s t)) := by
  unfold RawFactorArm
  iterate 2 apply D.every
  exact (dRawResidue M (z+2) (N+2) (depth+2) (paths+2) (lo+2) (hi+2) (t+2) 1).imp
    ((D.atPair M (w+2) 1 0).imp (D.atom M 0 (C+2)))

def RawFactorLaw (M : ZFCModel.{0}) (L R w z N depth paths lo hi : M.obj) : Prop :=
  ∀ t, M.mem t N → RawFactorArm M L w z N depth paths lo hi t ∨ RawFactorArm M R w z N depth paths lo hi t

theorem dRawFactorLaw (M : ZFCModel.{0}) (L R w z N depth paths lo hi : Nat) :
    M.D (fun s => RawFactorLaw M (s L) (s R) (s w) (s z) (s N) (s depth) (s paths) (s lo) (s hi)) := by
  unfold RawFactorLaw
  exact D.every ((D.atom M 0 (N+1)).imp
    ((dRawFactorArm M (L+1) (w+1) (z+1) (N+1) (depth+1) (paths+1) (lo+1) (hi+1) 0).either
     (dRawFactorArm M (R+1) (w+1) (z+1) (N+1) (depth+1) (paths+1) (lo+1) (hi+1) 0)))

theorem raw_factor_law_iff (U : GroupCode M)
    {B L R n w scan N space parent depth paths lo hi value : M.obj}
    (hn : M.mem n M.omega) (W : M.Map w n U.carrier)
    (T : InternalEvalTreeCode M U B n scan N space parent depth paths lo hi value) :
    RawFactorLaw M L R w M.empty N depth paths lo hi ↔ ResidueInFactor M L R w N depth paths lo hi := by
  have arm (C t : M.obj) (tn : M.mem t N) :
      RawFactorArm M C w M.empty N depth paths lo hi t ↔
        ∀ i, NodeResidue M N depth paths lo hi t i → M.mem (M.app w i) C := by
    constructor
    · intro h i r
      exact h _ _ ((raw_residue_iff U T tn).mpr r) (W.2 _ (insertion_residue_row hn T tn r)).2
    · intro h i x r xr
      exact (map_at W xr) ▸ h i ((raw_residue_iff U T tn).mp r)
  exact ⟨fun H t ht => (H t ht).elim (fun l => .inl ((arm L t ht).mp l)) (fun r => .inr ((arm R t ht).mp r)),
    fun H t ht => (H t ht).elim (fun l => .inl ((arm L t ht).mpr l)) (fun r => .inr ((arm R t ht).mpr r))⟩

def RawNeighborsAt (M : ZFCModel.{0}) (flags z N depth paths lo hi s t : M.obj) : Prop :=
  ∀ l h, M.atPair lo s l → M.atPair hi s h →
    (∀ i, l = M.succ i → RawResidue M z N depth paths lo hi t i → RawNonzero M flags z i) ∧
    (RawResidue M z N depth paths lo hi t h → RawNonzero M flags z h)

theorem dRawNeighborsAt (M : ZFCModel.{0}) (flags z N depth paths lo hi s t : Nat) :
    M.D (fun e => RawNeighborsAt M (e flags) (e z) (e N) (e depth) (e paths) (e lo) (e hi) (e s) (e t)) := by
  unfold RawNeighborsAt
  iterate 2 apply D.every
  refine (D.atPair M (lo+2) (s+2) 1).imp ((D.atPair M (hi+2) (s+2) 0).imp (D.both ?_ ?_))
  · exact D.every ((D.succEq M 2 0).imp
      ((dRawResidue M (z+3) (N+3) (depth+3) (paths+3) (lo+3) (hi+3) (t+3) 0).imp
        (dRawNonzero M (flags+3) (z+3) 0)))
  · exact (dRawResidue M (z+2) (N+2) (depth+2) (paths+2) (lo+2) (hi+2) (t+2) 0).imp
      (dRawNonzero M (flags+2) (z+2) 0)

def RawNeighborLaw (M : ZFCModel.{0}) (flags z N depth paths lo hi : M.obj) : Prop :=
  ∀ s t, M.mem s N → M.mem t N → RawAncestor M z depth paths s t →
    RawNeighborsAt M flags z N depth paths lo hi s t

theorem dRawNeighborLaw (M : ZFCModel.{0}) (flags z N depth paths lo hi : Nat) :
    M.D (fun e => RawNeighborLaw M (e flags) (e z) (e N) (e depth) (e paths) (e lo) (e hi)) := by
  unfold RawNeighborLaw
  iterate 2 apply D.every
  exact (D.atom M 1 (N+2)).imp ((D.atom M 0 (N+2)).imp
    ((dRawAncestor M (z+2) (depth+2) (paths+2) 1 0).imp
      (dRawNeighborsAt M (flags+2) (z+2) (N+2) (depth+2) (paths+2) (lo+2) (hi+2) 1 0)))

theorem raw_neighbor_law_iff (U : GroupCode M)
    {B n flags scan N space parent depth paths lo hi value : M.obj}
    (hn : M.mem n M.omega) (F : M.Map flags n M.two)
    (T : InternalEvalTreeCode M U B n scan N space parent depth paths lo hi value) :
    RawNeighborLaw M flags M.empty N depth paths lo hi ↔ ResidueNeighborLaw M flags N depth paths lo hi := by
  constructor
  · intro H s t sN tN anc
    have h := H s t sN tN ((raw_ancestor_iff T.parentCode sN).mpr anc) _ _ (T.loMap.2 _ sN).2 (T.hiMap.2 _ sN).2
    exact ⟨fun i e r => (raw_nonzero_iff F (insertion_residue_row hn T tN r)).mp
        (h.1 i e ((raw_residue_iff U T tN).mpr r)),
      fun r => (raw_nonzero_iff F (insertion_residue_row hn T tN r)).mp
        (h.2 ((raw_residue_iff U T tN).mpr r))⟩
  · intro H s t sN tN anc l h rl rh
    have le := map_at T.loMap rl
    have he := map_at T.hiMap rh
    subst l h
    have h := H s t sN tN ((raw_ancestor_iff T.parentCode sN).mp anc)
    refine ⟨fun i e r => ?_,fun r => ?_⟩
    · have p := (raw_residue_iff U T tN).mp r
      exact (raw_nonzero_iff F (insertion_residue_row hn T tN p)).mpr (h.1 _ e p)
    · have p := (raw_residue_iff U T tN).mp r
      exact (raw_nonzero_iff F (insertion_residue_row hn T tN p)).mpr (h.2 p)

def RawComponent (M : ZFCModel.{0}) (n top z N depth paths lo hi t u v : M.obj) : Prop :=
  M.mem u n ∧ M.mem v top ∧ M.mem u v ∧
    (∀ i, M.mem i v → ¬M.mem i u → RawResidue M z N depth paths lo hi t i) ∧
    (∀ i, u = M.succ i → ¬RawResidue M z N depth paths lo hi t i) ∧
    ¬RawResidue M z N depth paths lo hi t v

theorem dRawComponent (M : ZFCModel.{0}) (n top z N depth paths lo hi t u v : Nat) :
    M.D (fun e => RawComponent M (e n) (e top) (e z) (e N) (e depth) (e paths) (e lo) (e hi) (e t) (e u) (e v)) := by
  unfold RawComponent
  refine (D.atom M u n).both ((D.atom M v top).both ((D.atom M u v).both (D.both ?_ (D.both ?_ ?_))))
  · exact D.every ((D.atom M 0 (v+1)).imp ((D.atom M 0 (u+1)).neg.imp
      (dRawResidue M (z+1) (N+1) (depth+1) (paths+1) (lo+1) (hi+1) (t+1) 0)))
  · exact D.every ((D.succEq M (u+1) 0).imp
      (dRawResidue M (z+1) (N+1) (depth+1) (paths+1) (lo+1) (hi+1) (t+1) 0).neg)
  · exact (dRawResidue M z N depth paths lo hi t v).neg

theorem raw_component_iff (U : GroupCode M)
    {B n scan N space parent depth paths lo hi value t u v : M.obj}
    (T : InternalEvalTreeCode M U B n scan N space parent depth paths lo hi value)
    (tn : M.mem t N) :
    RawComponent M n (M.succ n) M.empty N depth paths lo hi t u v ↔
      ResidualComponent M n (NodeResidue M N depth paths lo hi t) u v := by
  constructor
  · rintro ⟨ul,vr,uv,all,before,after⟩
    exact ⟨ul,vr,uv,fun i ir iu => (raw_residue_iff U T tn).mp (all i ir iu),
      fun i e r => before i e ((raw_residue_iff U T tn).mpr r),fun r => after ((raw_residue_iff U T tn).mpr r)⟩
  · intro C
    exact ⟨C.loBound,C.hiBound,C.nonempty,
      fun i ir iu => (raw_residue_iff U T tn).mpr (C.every i ir iu),
      fun i e r => C.before i e ((raw_residue_iff U T tn).mp r),fun r => C.after ((raw_residue_iff U T tn).mp r)⟩

def RawComponentLaw (M : ZFCModel.{0}) (n top flags z N depth paths lo hi : M.obj) : Prop :=
  (∃ t, M.mem t N ∧ t ≠ z) → ∀ t u v, M.mem t N → RawComponent M n top z N depth paths lo hi t u v →
    ∃ i, M.mem i v ∧ ¬M.mem i u ∧ RawNonzero M flags z i

theorem dRawComponentLaw (M : ZFCModel.{0}) (n top flags z N depth paths lo hi : Nat) :
    M.D (fun e => RawComponentLaw M (e n) (e top) (e flags) (e z) (e N) (e depth) (e paths) (e lo) (e hi)) := by
  unfold RawComponentLaw
  apply D.imp (D.some ((D.atom M 0 (N+1)).both (D.equal M 0 (z+1)).neg))
  iterate 3 apply D.every
  exact (D.atom M 2 (N+3)).imp ((dRawComponent M (n+3) (top+3) (z+3) (N+3) (depth+3) (paths+3)
    (lo+3) (hi+3) 2 1 0).imp (D.some ((D.atom M 0 1).both
      ((D.atom M 0 2).neg.both (dRawNonzero M (flags+4) (z+4) 0)))))

theorem raw_component_law_iff (U : GroupCode M)
    {B n flags scan N space parent depth paths lo hi value : M.obj}
    (hn : M.mem n M.omega) (F : M.Map flags n M.two)
    (T : InternalEvalTreeCode M U B n scan N space parent depth paths lo hi value) :
    RawComponentLaw M n (M.succ n) flags M.empty N depth paths lo hi ↔
      ResidueComponentLaw M n flags N depth paths lo hi := by
  constructor
  · intro H extra t tn u v C
    obtain ⟨i,iv,iu,fl⟩ := H extra t u v tn ((raw_component_iff U T tn).mpr C)
    exact ⟨i,iv,iu,(raw_nonzero_iff F (collapse_cut_below hn C.hiBound iv)).mp fl⟩
  · intro H extra t u v tn C
    have h := (raw_component_iff U T tn).mp C
    obtain ⟨i,iv,iu,fl⟩ := H extra t tn u v h
    exact ⟨i,iv,iu,(raw_nonzero_iff F (collapse_cut_below hn h.hiBound iv)).mpr fl⟩

def RawLocalLaw (M : ZFCModel.{0}) (B L R n top w flags z N depth paths lo hi : M.obj) : Prop :=
  RawTreeGeometry M z N depth paths lo hi ∧ RawEnds M B w flags z N lo hi ∧
    RawFactorLaw M L R w z N depth paths lo hi ∧ RawComponentLaw M n top flags z N depth paths lo hi ∧
      RawNeighborLaw M flags z N depth paths lo hi

theorem dRawLocalLaw (M : ZFCModel.{0}) (B L R n top w flags z N depth paths lo hi : Nat) :
    M.D (fun e => RawLocalLaw M (e B) (e L) (e R) (e n) (e top) (e w) (e flags) (e z)
      (e N) (e depth) (e paths) (e lo) (e hi)) :=
  (dRawTreeGeometry M z N depth paths lo hi).both ((dRawEnds M B w flags z N lo hi).both
    ((dRawFactorLaw M L R w z N depth paths lo hi).both
    ((dRawComponentLaw M n top flags z N depth paths lo hi).both (dRawNeighborLaw M flags z N depth paths lo hi))))

theorem raw_local_law_iff (U : GroupCode M)
    {B L R n w flags scan N space parent depth paths lo hi value : M.obj}
    (hn : M.mem n M.omega) (W : M.Map w n U.carrier) (F : M.Map flags n M.two)
    (T : InternalEvalTreeCode M U B n scan N space parent depth paths lo hi value) :
    RawLocalLaw M B L R n (M.succ n) w flags M.empty N depth paths lo hi ↔
      EvalLocalLaw M B L R n w flags N depth paths lo hi := by
  constructor
  · rintro ⟨G,E,H,C,Nb⟩
    exact ⟨(raw_geometry_iff U T).mp G,(raw_ends_iff U hn W F T).mp E,
      (raw_factor_law_iff U hn W T).mp H,(raw_component_law_iff U hn F T).mp C,(raw_neighbor_law_iff U hn F T).mp Nb⟩
  · intro H
    exact ⟨(raw_geometry_iff U T).mpr H.geometry,(raw_ends_iff U hn W F T).mpr H.endpoints,
      (raw_factor_law_iff U hn W T).mpr H.factor,(raw_component_law_iff U hn F T).mpr H.components,
      (raw_neighbor_law_iff U hn F T).mpr H.neighbors⟩

end IU16410.DouchaMixed
