import IU883RealCodes
open IU16410 IU823FO IU823FO.Machine IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
universe u
namespace IU883.Global
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l : Γ → N M} {a b : Γ → Real M} {f g : Γ → M.obj}
variable {x y z w : Real M} {p n m r s t : N M} {F G : M.obj}

variable {L R : M.obj} {X : Event M}

def LeastGraph (X : Event M) (J : M.obj) :=
  (∀ z, M.mem z J ↔ ∃ (x : Real M) (i : N M), z = M.ordered x.v i.v ∧ first X i x) ∧
  ∀ (x : Real M) (i : N M), M.atPair J x.v i.v ↔ first X i x

theorem least_graph (h : Borel X) : ∃ J, LeastGraph X J := by
  let W := fun x : Real M => M.ordered x.v (index X x).v
  have v := RV.view (V.root M)
  obtain ⟨B,t'⟩ := real_range W (v.v.ord (index_num h v).v)
  let P := fun z => ∃ (x : Real M) (i : N M), z = M.ordered x.v i.v ∧ first X i x
  have d : D (base M) P := by
    apply D.exR
    apply D.exN
    have x' := (RV.view (V.last (base M))).up
    have i' := Num.norm (V.last (base M).up)
    exact ((V.root M).up.up.eq (x'.v.ord i'.v)).and (h.first.definable i' x')
  obtain ⟨J,e⟩ := sep B d
  have k (z) : M.mem z J ↔ P z := by
    rw [e]; refine ⟨And.right,fun t => ⟨?_,t⟩⟩
    obtain ⟨x,i,rfl,t⟩ := t
    apply (t' _).mpr; exact ⟨x,by unfold W; rw [index_eq t]⟩
  refine ⟨J,k,fun x i => ⟨fun p' => ?_,fun t => (k _).mpr ⟨_,_,rfl,t⟩⟩⟩
  obtain ⟨y,j,r,t⟩ := (k _).mp p'
  obtain ⟨a',b'⟩ := op_inj r
  rwa [Real.ext a',N.ext b']

/-- The same program and compact inverse serve both outputs. -/
theorem candidate_iff (L R : M.obj) (x : Real M) (i : N M) :
    Candidate L R i x ↔ ∃ q, Out x i q ∧ M.mem q.v R ∧
      (TLe q x ∧ TLe x q) ∧ degree (leftRow L q) ≠ degree (rightRow L q) := by
  constructor
  · rintro ⟨t',a',b',k⟩
    exact ⟨_,output t',a',(degree_eq _ _).mp b',k⟩
  · rintro ⟨q,o,a',b',k⟩
    obtain ⟨t',e⟩ := (out_iff _ _ _).mp o
    refine ⟨t',?_⟩
    rw [e]; exact ⟨a',(degree_eq _ _).mpr b',k⟩

def SearchCodes (L R : M.obj) :=
  ∃ (J : M.obj) (t b l f : Real M), LeastGraph (Candidate L R) J ∧
    Code t (fun i x => Total x i) ∧ Code b (Candidate L R) ∧
    Code l (first (Candidate L R)) ∧ Code f (fun _ x => ¬ success (Candidate L R) x)

theorem search_codes (h : Borel (Candidate L R)) : SearchCodes L R := by
  obtain ⟨J,j⟩ := least_graph h
  obtain ⟨t,t'⟩ := (total_borel M).pack
  obtain ⟨b,b'⟩ := h.pack
  obtain ⟨l,l'⟩ := h.first.pack
  obtain ⟨f,f'⟩ := h.success.neg.pack
  exact ⟨J,t,b,l,f,j,t',b',l',f'⟩

def Rule (L R : M.obj) (u v : Real M) (U V' : Real M → Real M) :=
  ∀ x : Real M,
    (∃ i, first (Candidate L R) i x ∧ Out x i (result x i) ∧
      U x = leftRow L (result x i) ∧ V' x = rightRow L (result x i)) ∨
    ((∀ q, ¬ Valid L R x q) ∧ U x = u ∧ V' x = v)

theorem exact_rule (h : Borel (Candidate L R)) (u v : Real M) :
    Rule L R u v (leftLabel L R u) (rightLabel L R v) := by
  intro x
  unfold leftLabel rightLabel chooseRow
  by_cases e : success (Candidate L R) x
  · have a' := index_first h e
    rw [ite_eq_left e,ite_eq_left e]
    exact .inl ⟨_,a',output a'.1.1,rfl,rfl⟩
  · rw [ite_eq_right e,ite_eq_right e]
    exact .inr ⟨fun _ k => e (valid_success k),rfl,rfl⟩

end IU883.Global
