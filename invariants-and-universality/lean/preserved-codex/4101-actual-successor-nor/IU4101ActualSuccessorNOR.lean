import IU4101ActualRankQueries

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101NumericBorel IU4101CircuitExtension IU4101RankLocalNOR IU4101ActualRankQueries
open IU4101RawCoordinates IU4101RawPayload IU4101RawNameCircuit IU4101SignedBasis IU4101FiniteBasis
open IU4101UniformRankEquations IU4101LimitLocation IU4102.Native Classical
noncomputable section
namespace IU4101ActualSuccessorNOR
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 35000000
set_option maxRecDepth 12400
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

variable {P : RawPlan M} {C R B E : M.obj}

def predLink (P : RawPlan M) (r a q : N M) :=
  IU4102.succ (rank P.I (lo q)) (rank P.I r) ∧
    lo (hi q) = lo a ∧ hi (hi q) = hi a

theorem pred_link_code (P : RawPlan M) : TriCode (predLink P) := by
  intro Γ A r a q dr da dq
  exact (succ_code (rank_code (V.const P.I) dq.lo) (rank_code (V.const P.I) dr)).and
    ((dq.hi.lo.eq da.lo).and (dq.hi.hi.eq da.hi))

def beforeB (P : RawPlan M) (R B E : M.obj) : Block P R (query P B E) :=
  callSome (predLink P) (pred_link_code P) (query_code P B E)

theorem before_read {r : N M} {i D : M.obj} (ia : M.mem i P.a)
    (si : IU4102.succ i (rank P.I r)) (a : N M) :
    Denotes (beforeB P R B E) D r a ↔ Eqv B E i D (lo a) (hi a) := by
  unfold beforeB
  rw [call_some_read]
  constructor
  · rintro ⟨q,⟨_,hq,a₀,a₁⟩,_,e⟩
    have qr := IU4101.succUniq P.H hq si
    exact qr ▸ a₀ ▸ a₁ ▸ e
  · intro e
    obtain ⟨u,ui,ok⟩ := index_at P ia
    refine ⟨cp u a,⟨?_,?_⟩,?_⟩
    · unfold Prior
      rw [lo_cp,ui]
      exact (si i).mpr (.inr rfl)
    · simpa only [predLink,lo_cp,hi_cp,ui,and_true] using si
    · simpa only [query,lo_cp,hi_cp,ui,ok,true_and] using e

def witnessB (P : RawPlan M) (R B E : M.obj) : Block P R (query P B E) :=
  andB
    (pull (rawB P R B E) (fun v => cp (hi (lo (lo v))) (cp (hi v) 0))
      (fun d => d.lo.lo.hi.cp (d.hi.cp (Num.const 0))))
    (pull (beforeB P R B E) (fun v => cp (hi (lo v)) (hi v)) (fun d => d.lo.hi.cp d.hi))

def avoidsB (P : RawPlan M) (R B E : M.obj) : Block P R (query P B E) :=
  andB
    (pull (rawB P R B E) (fun u => cp (lo (lo u)) (cp (hi u) 0))
      (fun d => d.lo.lo.cp (d.hi.cp (Num.const 0))))
    (notB (existsB (witnessB P R B E)))

def forwardB (P : RawPlan M) (R B E : M.obj) := notB (existsB (avoidsB P R B E))

theorem forward_read (basis : Refined P C R) {r : N M} (ok : active P r)
    {i D : M.obj} (ia : M.mem i P.a) (si : IU4102.succ i (rank P.I r))
    (dx : M.mem D P.X) (a : N M) :
    Denotes (forwardB P R B E) D r a ↔
      Forward B E i D (rawPath (rank P.I r) D (lo a)) (rawPath (rank P.I r) D (hi a)) := by
  let j := rank P.I r
  have ja : M.mem j P.a := active_mem ok
  have w (v : N M) : Denotes (witnessB P R B E) D r v ↔
      M.mem (hi v).v (rawPath j D (hi (lo (lo v)))) ∧ Eqv B E i D (hi (lo v)) (hi v) := by
    unfold witnessB
    rw [and_read]
    change Denotes (rawB P R B E) D r (cp (hi (lo (lo v))) (cp (hi v) 0)) ∧
      Denotes (beforeB P R B E) D r (cp (hi (lo v)) (hi v)) ↔ _
    rw [raw_read basis ok dx,before_read ia si]
    simp only [lo_cp,hi_cp]
    exact and_congr (succ_mask ja si dx _ _) Iff.rfl
  have m (u : N M) : Denotes (avoidsB P R B E) D r u ↔
      M.mem (hi u).v (rawPath j D (lo (lo u))) ∧
        ¬ ∃ v : N M, M.mem v.v (rawPath j D (hi (lo u))) ∧ Eqv B E i D (hi u) v := by
    unfold avoidsB
    rw [and_read,not_read,exists_read]
    change Denotes (rawB P R B E) D r (cp (lo (lo u)) (cp (hi u) 0)) ∧
      ¬ (∃ v : N M, lo v = u ∧ Denotes (witnessB P R B E) D r v) ↔ _
    rw [raw_read basis ok dx]
    simp only [lo_cp,hi_cp,w]
    refine and_congr (succ_mask ja si dx _ _) (not_congr ⟨?_,?_⟩)
    · rintro ⟨v,h,h'⟩
      exact ⟨hi v,by simpa only [h] using h'⟩
    · rintro ⟨v,h⟩
      exact ⟨cp u v,lo_cp _ _,by simpa only [lo_cp,hi_cp] using h⟩
  unfold forwardB
  simp only [not_read,exists_read,m,Forward]
  constructor
  · intro no k hk
    exact Classical.byContradiction (fun z => no ⟨cp a k,lo_cp _ _,by simpa only [lo_cp,hi_cp] using And.intro hk z⟩)
  · rintro yes ⟨v,e,h,n⟩
    apply n
    rw [e]
    exact yes (hi v) (e ▸ h)

def plane (P : RawPlan M) (T : M.obj) (r : N M) :=
  read M T (rank P.I r)

theorem plane_code (P : RawPlan M) (T : M.obj) {r : Γ → N M} (dr : Num A r) :
    V A (fun a => plane P T (r a)) :=
  (V.const T).rd (rank_code (V.const P.I) dr)

theorem phys_parent_code {Z k r n : Γ → M.obj}
    (dZ : V A Z) (dk : V A k) (dr : V A r) (dn : V A n) :
    IU823FO.D A (fun s => ParentCoord (Z s) (k s) (r s) (n s)) := by
  exact (((dk.ord (dr.ord dn)).mem dZ)).congr (fun a =>
    ⟨fun h => ⟨_,(val_iff _ _ _).mpr h,(pair_iff _ _ _).mpr rfl⟩,
      fun ⟨o,h,e⟩ => (pair_iff _ _ _).mp e ▸ (val_iff _ _ _).mp h⟩)

theorem no_parent_code {Z k : Γ → M.obj} (dZ : V A Z) (dk : V A k) :
    IU823FO.D A (fun a => ¬ ∃ r n, ParentCoord (Z a) (k a) r n) := by
  apply IU823FO.D.neg
  apply IU823FO.D.ex
  apply IU823FO.D.ex
  exact phys_parent_code dZ.up.up dk.up.up (V.last A).up (V.last A.up)

def roots (P : RawPlan M) (T : M.obj) (r a : N M) :=
  (¬ ∃ s n, ParentCoord (plane P T r) (lo a).v s n) ∧
    (¬ ∃ s n, ParentCoord (plane P T r) (hi a).v s n)

theorem roots_code (P : RawPlan M) (T : M.obj) : NumRel (roots P T) :=
  fun dr da => (no_parent_code (plane_code P T dr) da.lo.v).and
    (no_parent_code (plane_code P T dr) da.hi.v)

def parentLink (P : RawPlan M) (T : M.obj) (r a q : N M) :=
  ParentCoord (plane P T r) (lo a).v (rank P.I (lo q)) (lo (hi q)).v ∧
    ParentCoord (plane P T r) (hi a).v (rank P.I (lo q)) (hi (hi q)).v

theorem parent_link_code (P : RawPlan M) (T : M.obj) : TriCode (parentLink P T) := by
  intro Γ A r a q dr da dq
  exact (phys_parent_code (plane_code P T dr) da.lo.v (rank_code (V.const P.I) dq.lo) dq.hi.lo.v).and
    (phys_parent_code (plane_code P T dr) da.hi.v (rank_code (V.const P.I) dq.lo) dq.hi.hi.v)

def parentB (P : RawPlan M) (R B E T : M.obj) : Block P R (query P B E) :=
  orB (staticB (roots P T) (roots_code P T) (query_code P B E))
    (callSome (parentLink P T) (parent_link_code P T) (query_code P B E))

theorem parent_read (basis : Refined P C R) (ha : IU4102.ord P.a)
    {T i D : M.obj} {r : N M} (ok : active P r)
    (si : IU4102.succ i (rank P.I r)) (pl : ParentPlan M.omega i (plane P T r))
    (dx : M.mem D P.X) (a : N M) :
    Denotes (parentB P R B E T) D r a ↔ ParentTest B E (plane P T r) D (lo a) (hi a) := by
  unfold parentB
  simp only [or_read,static_read basis _ _ _ _ dx,call_some_read]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨q,⟨_,h₀,h₁⟩,_,z⟩
    exact ⟨rank P.I (lo q),lo (hi q),hi (hi q),h₀,h₁,z⟩
  · rintro ⟨s,n,m,h₀,h₁,z⟩
    have sr := (si s).mpr (pl.typed _ _ _ h₀).2.1
    obtain ⟨u,ur,ua⟩ := index_at P (ha.1 _ (active_mem ok) s sr)
    refine ⟨cp u (cp n m),⟨?_,?_⟩,?_⟩
    · have t : M.mem s (rank P.I r) := sr
      simpa only [Prior,lo_cp,ur] using t
    · simpa only [parentLink,lo_cp,hi_cp,ur] using And.intro h₀ h₁
    · simpa only [query,lo_cp,hi_cp,ur,ua,true_and] using z

def succB (P : RawPlan M) (R B E T : M.obj) :=
  andB (forwardB P R B E)
    (andB (pull (forwardB P R B E) (fun a => cp (hi a) (lo a)) (fun d => d.hi.cp d.lo))
      (parentB P R B E T))

theorem succ_read (basis : Refined P C R) (ha : IU4102.ord P.a)
    {T i D : M.obj} {r : N M} (ok : active P r) (ia : M.mem i P.a)
    (si : IU4102.succ i (rank P.I r)) (pl : ParentPlan M.omega i (plane P T r))
    (dx : M.mem D P.X) (a : N M) :
    Denotes (succB P R B E T) D r a ↔
      Forward B E i D (rawPath (rank P.I r) D (lo a)) (rawPath (rank P.I r) D (hi a)) ∧
      Forward B E i D (rawPath (rank P.I r) D (hi a)) (rawPath (rank P.I r) D (lo a)) ∧
        ParentTest B E (plane P T r) D (lo a) (hi a) := by
  unfold succB
  rw [and_read,and_read]
  change Denotes (forwardB P R B E) D r a ∧
    Denotes (forwardB P R B E) D r (cp (hi a) (lo a)) ∧ Denotes (parentB P R B E T) D r a ↔ _
  rw [forward_read basis ok ia si dx,forward_read basis ok ia si dx,parent_read basis ha ok si pl dx]
  simp only [lo_cp,hi_cp]

end IU4101ActualSuccessorNOR
