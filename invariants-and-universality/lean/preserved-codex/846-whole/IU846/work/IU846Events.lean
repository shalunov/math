import IU846Sections

/-!
A separating event is null for the represented input and has full mass
for both of the other laws. Joint domination is ordinary absolute
continuity for the null ideal of the sum, including zero coefficients.
-/
open FirstOrder FirstOrder.Language IU841 IU841.Link
namespace IU846
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K P Q N A B L T V : M}

def separating (d : Data M) (N P Q A : M) : Prop :=
  sub A d.Y ∧ ap N A d.O ∧ ap P A d.I ∧ ap Q A d.I

def jointlyAC (d : Data M) (N P Q K : M) : Prop :=
  ∀ A, ap N A d.O → ap P A d.O → ap Q A d.O → ap K A d.O

theorem difference (h : d.Inputs K) (B A : M) :
    ∃ W, spec W (fun t => E t B ∧ ¬ E t A) := by
  have hd : (Set.univ : Set M).Definable₁ Language.graph {t | ¬ E t A} :=
    Form.neg (Form.mem (Form.varAt (0 : Fin 1)) (Form.param A))
  exact h.zf.separation _ hd B

theorem fullEq (F : d.FiniteOps) (pr : d.prob d.Y P)
    (full : ap P A d.I) (B : M) (by' : sub B d.Y)
    (apart : ∀ i, E i B → ¬ E i A) (reg : d.Regularity) : ap P B d.O := by
  have fp : d.finite P := pr.1
  obtain ⟨x,_,bx⟩ := fp.val by'
  obtain ⟨C,y,_,cy,add⟩ := pr.1.2.2.1 _ _ _ _ full bx
    (fun ⟨i,ia,ib⟩ => apart i ib ia)
  have y1 := reg.mono _ fp _ _ _ _ cy pr.2 (apTyped fp.1.1 cy).1
  exact (F.cancel _ _ _ add).1.mp y1 ▸ bx

theorem offAC (h : d.Inputs K) (F : d.FiniteOps) (reg : d.Regularity)
    (pn : d.prob d.Y N) (pp : d.prob d.Y P) (pq : d.prob d.Y Q)
    (ac : jointlyAC d N P Q K) (sa : separating d N P Q A)
    {S : M} (ls : d.finite S) (res : Data.restrictOff K S A) : d.ac N S := by
  intro b bz
  obtain ⟨v,_,bv⟩ := ls.val (apTyped pn.1.1.1 bz).1
  obtain ⟨c,hc,cv⟩ := res _ _ bv
  have cb : sub c b := fun _ e => ((hc _).mp e).1
  obtain ⟨x,nx,cx⟩ := Data.finite.val (d := d) pn.1 (subTrans cb (apTyped pn.1.1.1 bz).1)
  have cz := F.bottom _ nx (reg.mono _ pn.1 _ _ _ _ cx bz cb)
  have cy := (apTyped h.prior.1.1.1 cv).1
  have dis : ∀ i, E i c → ¬ E i A := fun _ e => ((hc _).mp e).2
  have zero := ac c (cz ▸ cx) (fullEq F pp sa.2.2.1 c cy dis reg)
    (fullEq F pq sa.2.2.2 c cy dis reg)
  exact apUnique h.prior.1.1 cv zero ▸ bv

end IU846
