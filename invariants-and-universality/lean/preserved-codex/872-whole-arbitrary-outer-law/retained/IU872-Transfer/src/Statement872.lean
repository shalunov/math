import SupportStep872

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} {h : M.Model} {D q I J a b S U L K f T : V}

namespace ArrayData
variable (A : h.ArrayData D q I a) (B : h.ArrayData D q J b)

/-- The old value is read from z. Fresh randomness is one independent
tape, represented by its singleton array with index 0. -/
def Resample (K f s j : V) :=
  ∀ i, M.E i I → M.AE I (h.space I h.tape) fun z =>
    M.AE (M.succ M.zero) (h.space (M.succ M.zero) h.tape) fun r =>
      ∃ t w, M.App r.val M.zero t ∧ M.IsFun w I h.tape ∧ M.Agrees i z.val t w ∧
        (M.App K i j ↔ M.Changes A.draw f s z.val w j)

def Pattern (L K f s j : V) :=
  A.Prob (fun d => ∀ i : M.El I, M.App K i.val j ↔
    M.ComputesAt L f (M.op s d.val) i.val j) ∧
  A.Resample K f s j ∧
  ((¬ ∃ i, M.App K i j) → ∃ u, M.E u D ∧ A.Prob (fun d => M.Output f s d.val j u))

def Factors (S L K f j C : V) :=
  ∃ G, M.IsFun G (h.prod S (h.space C D)) D ∧
    ∀ s, M.E s S → A.Pattern L K f s j → A.Prob (fun d =>
      ∃ x v, M.IsFun x C D ∧ M.Restriction d.val C x ∧
        M.App G (M.op s x) v ∧ M.Output f s d.val j v)

include A in
/-- C is the j-th column of K. An internal factor is precisely a
saturated graph on the retained tape array and the output tape. -/
theorem factor_graph (ad : h.AD) (d : h.Degrees D q L) {j C : V}
    (col : M.Column I K j C) :
    ∃ r, ∃ c : M.Cover r (h.space C h.tape) (h.space C D),
      (∀ x y, M.App r x y ↔ M.IsFun x C h.tape ∧ M.IsFun y C D ∧ M.Lifts C q x y) ∧
      ∀ g : M.El (h.prod S (h.space C D)) → M.El D,
        JointGraph h c d.cover S g ↔ M.MapInternal _ _ g := by
  have sub : M.Sub C M.N := fun i hi => A.subset _ (((col i).mp hi).1)
  obtain ⟨r,c,er⟩ := h.array_cover ad (h.sub_count sub) d.cover
  exact ⟨r,c,er,joint_graph_iff h c d.cover S⟩

/-- The extra outputs of the archived endpoint are included: simultaneous
incidence, parameter bounds for every member, factor graphs and one
joint image for the whole empty-support block. -/
def Supports (J b S U L f : V) :=
  ∃ K, M.Sub K (h.prod I J) ∧ M.DisjointRows K ∧
    (∀ j, M.E j J → ∃ C, M.Column I K j C ∧ M.Finite C ∧ A.Factors S L K f j C) ∧
    M.Mass S U (fun s => ∀ j : M.El J, A.Pattern L K f s.val j.val) ∧
    M.Mass S U (fun s => A.Prob (fun d => ∀ i : M.El I, ∀ j : M.El J,
      M.App K i.val j.val ↔ M.ComputesAt L f (M.op s.val d.val) i.val j.val)) ∧
    (∀ i j x y, M.App K i j → M.App a i x → M.App b j y → h.TuringLe x y) ∧
    ∃ E c W, M.EmptyBlock J K E ∧ M.Restriction b E c ∧ M.IsFun c E h.tape ∧
      h.Sample D q E c W ∧ M.RK S (h.space E D) U W

/-- Last step in the book's forward proof. -/
theorem supports_to_right (s : A.Supports J b S U L f) : h.ObjectRight S U D q I a J b := by
  obtain ⟨K,hk,dis,_,_,_,bd,E,c,W,e,r,hc,t,w⟩ := s
  obtain ⟨R,g,hd,ig,u⟩ := h.choose_rows A.subset hk dis e
  exact ⟨E,R,g,c,W,fun j hj => ((e j).mp hj).1,hd,ig,
    fun j i x y a' => bd i j x y (u j i a'),hc,r,t,w⟩

/-- Precisely the universal statement still to be shown. -/
def AllSupports (S U L T : V) :=
  ∀ f, M.IsFun f (h.prod S (h.space I D)) (h.space J D) →
    M.Push (h.prod S (h.space I D)) (h.space J D) T f B.law → A.Supports J b S U L f

theorem forward_from_supports (all : A.AllSupports B S U L T)
    (r : M.RK (h.prod S (h.space I D)) (h.space J D) T B.law) :
    h.ObjectRight S U D q I a J b := by
  obtain ⟨f,hf,ef⟩ := r
  exact A.supports_to_right (all f hf ef)

/-- Exact every-witness quantifier including the support predicate.
The internal graph is unique for each extensional function. -/
theorem supports_iff (t : h.Tensor S (h.space I D) U A.law T) (L : V) :
    A.AllSupports B S U L T ↔ ∀ F, A.Witness B S U F →
      ∃ g, M.MapRep _ _ F g ∧ A.Supports J b S U L g := by
  constructor
  · intro all F hf
    obtain ⟨g,hg,pg⟩ := (A.witness_iff B t F).mp hf
    exact ⟨g,hg,all g hg.1 pg⟩
  · intro all f hf pf
    obtain ⟨g,hg,k⟩ := all hf.eval ((A.witness_iff B t _).mpr ⟨f,hf.rep,pf⟩)
    have e : g = f := h.fun_ext hg.1 hf (fun x hx y gy => by
      have eq := h.app_unique hg.1 gy (hg.2 ⟨x,hx⟩)
      exact eq.symm ▸ hf.rep.2 ⟨x,hx⟩)
    exact e ▸ k

def ObjectStatement (S U L T : V) :=
  (M.RK (h.prod S (h.space I D)) (h.space J D) T B.law ↔ h.ObjectRight S U D q I a J b) ∧
  A.AllSupports B S U L T

def CodeStatement (S U L : V) :=
  ((∃ F, A.Witness B S U F) ↔ A.CodeRight B S U) ∧
  ∀ F, A.Witness B S U F → ∃ g, M.MapRep _ _ F g ∧ A.Supports J b S U L g

theorem statement_iff (ad : h.AD) (d : h.Degrees D q L)
    (t : h.Tensor S (h.space I D) U A.law T) :
    A.ObjectStatement B S U L T ↔ A.CodeStatement B S U L :=
  and_congr (iff_congr (A.rk_iff B t) (A.right_iff B ad d.cover)) (A.supports_iff B t L)

theorem remaining_iff :
    A.ObjectStatement B S U L T ↔ A.AllSupports B S U L T ∧
      (h.ObjectRight S U D q I a J b → M.RK (h.prod S (h.space I D)) (h.space J D) T B.law) :=
  ⟨fun p => ⟨p.2,p.1.mpr⟩,
    fun p => ⟨⟨A.forward_from_supports B p.1,p.2⟩,p.1⟩⟩

end ArrayData
end IU872.ZF.Ops.Model

namespace IU872.ZF.ZFAD
universe u
variable {V : Type u} {E : V → V → Prop}

/-- Existence of the interpreted objects, transport of the complete
statement, and the two outstanding obligations. No truth value for
the matching assertions is required as input. -/
theorem statement_transfer (z : ZFAD E) {S U I a J b : V} (u : z.ops.Ultra S U)
    (hi : z.ops.Sub I z.ops.N) (hj : z.ops.Sub J z.ops.N)
    (ha : z.ops.IsFun a I z.model.tape) (hb : z.ops.IsFun b J z.model.tape) :
    z.model.Transfer S U I a J b ∧
    ∀ D q L, z.model.Degrees D q L →
      ∀ (A : z.model.ArrayData D q I a) (B : z.model.ArrayData D q J b) T,
        z.model.Tensor S (z.model.space I D) U A.law T →
        (A.ObjectStatement B S U L T ↔ A.CodeStatement B S U L) ∧
        (A.ObjectStatement B S U L T ↔ A.AllSupports B S U L T ∧
          (z.model.ObjectRight S U D q I a J b →
            z.ops.RK (z.model.prod S (z.model.space I D)) (z.model.space J D) T B.law)) :=
  ⟨z.transfer_8_7_2 u hi hj ha hb,fun _ _ _ d A B _ t =>
    ⟨A.statement_iff B z.rounds d t,A.remaining_iff B⟩⟩

end IU872.ZF.ZFAD
