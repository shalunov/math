import RR.ModelCubeLabels
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


def Chain (d l : N M) (F : N M → N M → Prop) (n : N M) (P : N M → Prop) :=
  (∀ x, ¬derivative d l P x) ∧
  (∀ x, P x → cell d l x ∧ ∀ i, i < n → Cross d l F i x) ∧
    alt (limit d l) (fun x => cap d l n x ∧ P x)

theorem chain_zero (d l : N M) (F : N M → N M → Prop) : Chain d l F 0 (vertex d l) :=
  ⟨vertex_closed _ _,fun _ p => ⟨p.1,fun _ b => (nlt (zle _) b).elim⟩,cap_zero _ _⟩

theorem cut_def (p : LocalPred M P) (f : SeqDef M F) (n : N M) :
    LocalPred M (fun x => P x ∧ F n x) :=
  fun t => (p t).and (f (Num.const _) t)

theorem cut_cross (p : LocalPred M P) (f : SeqDef M F)
    (v : ¬derivative d l P x) (t : derivative d l (fun x => P x ∧ F n x) x) :
    Cross d l F n x := by
  obtain ⟨y,h,_,a⟩ := deriv_some (cut_def p f n) t
  apply Classical.byContradiction
  intro e
  apply v
  refine (alt_iff (fun i => (faceD _ _ (Num.const _) i).and (p i))
    (fun i => (faceD _ _ (Num.const _) i).and (cut_def p f n i)) ?_).mpr t
  intro z _
  refine ⟨fun w => ⟨w.1,w.2,?_⟩,fun w => ⟨w.1,w.2.1⟩⟩
  exact Classical.byContradiction (fun b => e ⟨y,z,h.2.1,w.1.2.1,sub_face h,sub_face w.1,a,b⟩)

theorem chain_next (p : LocalPred M P) (f : SeqDef M F) (s : Sides d l F)
    (h : n < d) (b : 0 < l) (c : Chain d l F n P) :
    Chain d l F (S n) (derivative d l (fun x => P x ∧ F n x)) := by
  have q : LocalPred M (fun x => P x ∧ F n x) := cut_def p f n
  refine ⟨square_zero q d l,fun x t => ?_,(stokes (cap_pred _ _ _) q _ _).mpr ?_⟩
  · obtain ⟨y,g,v,_⟩ := deriv_some q t
    refine ⟨g.1,fun i j => ?_⟩
    rcases ltS.mp j with rfl|e
    · exact cut_cross p f (c.1 _) t
    exact cross_up (sub_face g) ((c.2.1 y v).2 i e)
  refine (alt_iff (fun y => (boundary_pred (cap_pred _ _ _) _ _ y).and (q y))
    (fun y => (cap_pred _ _ _ y).and (p y)) ?_).mpr c.2.2
  intro y _
  constructor
  · rintro ⟨v,u,t⟩
    exact ⟨(cap_cut s h b (c.2.1 _ u).2).mp ⟨v,t⟩,u⟩
  rintro ⟨v,u⟩
  obtain ⟨r,t⟩ := (cap_cut s h b (c.2.1 _ u).2).mpr v
  exact ⟨r,u,t⟩

theorem chain_code (p : LocalPred M P) (c : Chain d l F n P) :
    ∃ a, Chain d l F n (Mask a) := by
  obtain ⟨a,t⟩ := Energy.bounded_code p ⟨limit d l,fun _ v => cell_bound (c.2.1 _ v).1⟩
  exact ⟨a,(show Mask a = P from funext (fun w => propext (t w))).symm ▸ c⟩

theorem chainD (f : SeqDef M F) (d l : N M) (v : Num A i) (w : Num A j) :
    D A (fun z => Chain d l F (i z) (Mask (j z))) := by
  have a := Num.norm (V.last A)
  have b := Num.norm (V.last A.up)
  apply D.and
  · apply D.allN
    exact (derivD (T:=fun z => Mask (j z.1)) _ _ (maskD w.up.up b) a).neg
  apply D.and
  · apply D.allN
    apply D.imp (maskD w.up a)
    apply D.and (cellD _ _ a)
    apply D.allN
    exact (b.lt v.up.up).imp (crossD f _ _ b a.up)
  exact altD (T:=fun z x => cap d l (i z) x ∧ Mask (j z) x) (Num.const _)
    ((capD _ _ v.up a).and (maskD w.up a))

/-- Discrete Poincaré–Miranda for internal dimensions and internal side lengths. -/
theorem discrete_miranda (f : SeqDef M F) (s : Sides d l F) (b : 0 < l) :
    ∃ x, cap d l d x ∧ ∀ i, i < d → Cross d l F i x := by
  have j : ∃ a, Chain d l F d (Mask a) := by
    apply D.ind (r:=fun n => n ≤ d → ∃ a, Chain d l F n (Mask a)) _ _ _ d (refl _)
    · have u := Num.norm (V.root M)
      apply D.imp (u.le (Num.const _))
      apply D.exN
      exact chainD f d l u.up (Num.norm (V.last _))
    · exact fun _ => chain_code (vertexD _ _) (chain_zero _ _ _)
    intro n ih v
    obtain ⟨a,t⟩ := ih (ll (.inr (next n)) v)
    have p : LocalPred M (Mask a) := fun x => maskD (Num.const _) x
    exact chain_code (deriv_pred (cut_def p f n) d l) (chain_next p f s (Sle.mp v) b t)
  obtain ⟨a,t⟩ := j
  obtain ⟨x,_,u,v⟩ := alt_some (fun x => (cap_pred _ _ _ x).and (maskD (Num.const _) x)) t.2.2
  exact ⟨x,u,(t.2.1 _ v).2⟩

end RR.Internal.Cubical
