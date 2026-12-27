import IU885Stability

/-! Internal Martin-image tests. Neither a cone theorem nor any
identification between the register-machine degrees here and an
alternative presentation of internal degrees occurs as an assumption. -/

namespace InvariantsUniversality.Internal884.Q885
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {D Q F W H A B r q : M}

def Ultra (Q W : M) :=
  (∀ B, B ∈ₘ W → Sub B Q) ∧ Q ∈ₘ W ∧ ¬∅ₘ ∈ₘ W ∧
  (∀ B C, B ∈ₘ W → Sub B C → Sub C Q → C ∈ₘ W) ∧
  (∀ B C, B ∈ₘ W → C ∈ₘ W → cap B C ∈ₘ W) ∧
   ∀ B C, Sub B Q → (∀ q, q ∈ₘ C ↔ q ∈ₘ Q ∧ ¬q ∈ₘ B) → B ∈ₘ W ∨ C ∈ₘ W

def MartinImage (F Q W : M) :=
  ∀ B, Sub B Q → (B ∈ₘ W ↔ ∃ b, Tape b ∧ ∀ x d q,
    Tape x → Computes x b → DegreeOf x d → edge F d q → q ∈ₘ B)

def Section (Q A r B : M) := ∀ q, q ∈ₘ B ↔ q ∈ₘ Q ∧ edge A r q

def Rows (Q W A H : M) :=
  ∀ r, r ∈ₘ H ↔ Tape r ∧ ∃ B, Section Q A r B ∧ B ∈ₘ W

def Matches (H A q : M) := FairAE ωₘ (fun r => r ∈ₘ H ↔ edge A r q)

def Commutes (Q W : M) :=
  ∀ A, Sub A (prod (power ωₘ) Q) →
    ∃ H G, Rows Q W A H ∧ (∀ q, q ∈ₘ G ↔ q ∈ₘ Q ∧ Matches H A q) ∧ G ∈ₘ W

def Threshold (F A H r t : M) :=
  ∀ x d q, Tape x → Computes x t → DegreeOf x d → edge F d q →
    (r ∈ₘ H ↔ edge A r q)

theorem rows_exist (Q W A : M) : ∃ H, Rows Q W A H := by
  obtain ⟨H,e⟩ := separation (power ωₘ) (fun r => ∃ B, Section Q A r B ∧ B ∈ₘ W)
    (by iu884_formula)
  exact ⟨H,fun r => (e r).trans (and_congr_left fun _ => power_spec)⟩

theorem thresholds (g : MapOn F D Q) (w : Ultra Q W) (p : MartinImage F Q W)
    (u : Rows Q W A H) (r : M) (h : Tape r) :
    ∃ t, Tape t ∧ Threshold F A H r t := by
  obtain ⟨B,k⟩ := separation Q (edge A r) (by iu884_formula)
  have v : Sub B Q := fun _ l => ((k _).mp l).1
  have e : r ∈ₘ H ↔ B ∈ₘ W := by
    rw [u,and_iff_right h]
    refine ⟨?_,fun l => ⟨_,k,l⟩⟩
    rintro ⟨C,a,b⟩
    have eq : C = B := ZF.ext fun q => (a q).trans (k q).symm
    exact eq ▸ b
  by_cases l : B ∈ₘ W
  · obtain ⟨t,z,c⟩ := (p B v).mp l
    exact ⟨t,z,fun x d q i j a b =>
      iff_of_true (e.mpr l) ((k q).mp (c x d q i j a b)).2⟩
  obtain ⟨C,f⟩ := separation Q (fun q => ¬ q ∈ₘ B) (by iu884_formula)
  have o := (w.2.2.2.2.2 B C v f).resolve_left l
  obtain ⟨t,z,c⟩ := (p C (w.1 _ o)).mp o
  exact ⟨t,z,fun x d q i j a b => iff_of_false (mt e.mp l)
    (fun m => ((f q).mp (c x d q i j a b)).2 ((k q).mpr ⟨(g.val b).2,m⟩))⟩

def MatchesCut (H A q : M) :=
  ∀ k, k ∈ₘ ωₘ → ∃ U, Budget U k ∧ ∀ r, Tape r → ¬(r ∈ₘ H ↔ edge A r q) → r ∈ₘ U

theorem matches_iff : MatchesCut H A q ↔ Matches H A q := by
  constructor
  · intro h k hk
    obtain ⟨U,t,e⟩ := h k hk
    obtain ⟨u,v⟩ := (budget_iff U k).mp t
    exact ⟨U,u,e,v⟩
  · intro h k hk
    obtain ⟨U,u,e,v⟩ := h k hk
    exact ⟨U,(budget_iff U k).mpr ⟨u,v⟩,e⟩

set_option maxHeartbeats 3000000 in
theorem good_exists (H A Q : M) :
    ∃ G, ∀ q, q ∈ₘ G ↔ q ∈ₘ Q ∧ Matches H A q := by
  obtain ⟨G,k⟩ := separation Q (MatchesCut H A) (by iu884_formula)
  exact ⟨G,fun q => (k q).trans (and_congr_right fun _ => matches_iff)⟩

theorem fair_inter {P R : M → Prop} (a : FairAE ωₘ P) (b : FairAE ωₘ R) :
    FairAE ωₘ (fun x => P x ∧ R x) := by
  intro k hk
  obtain ⟨m,hm,_,v⟩ := twice_cost hk
  obtain ⟨U,u,h,t⟩ := outer_union (P:=fun x => ¬P x) (Q:=fun x => ¬R x)
    hk hm v (a m hm) (b m hm)
  refine ⟨U,u,fun x hx z => h x hx ?_,t⟩
  by_cases p : P x
  · exact .inr fun r => z ⟨p,r⟩
  · exact .inl p

theorem failure_base (w : Ultra Q W) (p : MartinImage F Q W) (bad : ¬Commutes Q W) :
    ∃ A H b, Sub A (prod (power ωₘ) Q) ∧ Rows Q W A H ∧ Tape b ∧
      ∀ x d q, Tape x → Computes x b → DegreeOf x d → edge F d q → ¬Matches H A q := by
  obtain ⟨A,t⟩ := not_forall.mp bad
  have ha : Sub A (prod (power ωₘ) Q) := Classical.byContradiction fun h => t fun a => (h a).elim
  obtain ⟨H,u⟩ := rows_exist Q W A
  obtain ⟨G,v⟩ := good_exists H A Q
  have k : ¬ G ∈ₘ W := fun h => t fun _ => ⟨H,G,u,v,h⟩
  obtain ⟨B,l⟩ := separation Q (fun q => ¬q ∈ₘ G) (by iu884_formula)
  have e := (w.2.2.2.2.2 G B (fun _ h => ((v _).mp h).1) l).resolve_left k
  obtain ⟨b,m,f⟩ := (p B (w.1 _ e)).mp e
  refine ⟨A,H,b,ha,u,m,fun x d q hx c y a h => ?_⟩
  obtain ⟨j,o⟩ := (l q).mp (f x d q hx c y a)
  exact o ((v q).mpr ⟨j,h⟩)

end InvariantsUniversality.Internal884.Q885
