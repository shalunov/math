import Asymmetry621
open IU16410
namespace IU621
universe u

variable {M : Sets.{u}} {a b x y z V F G n i t : M.obj}

def ClearBox (M : Sets.{u}) (R x y n : M.obj) : Prop :=
  ∀ a b, M.mem a (Cantor M) → M.mem b (Cantor M) →
    Near M x n a → Near M y n b → ¬ M.atPair R a b

def InsideBox (M : Sets.{u}) (R x y : M.obj) : Prop :=
  ∃ n, M.mem n M.omega ∧ ClearBox M R x y n

theorem ZF.insideDef (h : ZF M) : D3 M (InsideBox M) := by
  intro C R x y hR hx hy
  unfold InsideBox ClearBox
  apply Ctx.ex
  refine Ctx.conj (Ctx.mem C.head (Ctx.const _ _)) ?_
  apply Ctx.all
  apply Ctx.all
  have a := Ctx.lift C.next.head
  have b := C.next.next.head
  have n := Ctx.lift (Ctx.lift C.head)
  exact Ctx.imp (Ctx.mem a (Ctx.const _ _)) (Ctx.imp (Ctx.mem b (Ctx.const _ _))
    (Ctx.imp (nearDef _ _ _ _ _ (Ctx.lift (Ctx.lift (Ctx.lift hx))) n a)
      (Ctx.imp (nearDef _ _ _ _ _ (Ctx.lift (Ctx.lift (Ctx.lift hy))) n b)
        (Ctx.neg (Ctx.edge h (Ctx.lift (Ctx.lift (Ctx.lift hR))) a b)))))

theorem ZF.sectionPoint (h : ZF M) [iu : IU611.ZF M] (cf : Cover M (Cantor M) F) :
    ∃ x, M.mem x (Cantor M) ∧ ∀ i, M.mem i M.omega → ∀ y n,
      M.mem y (Cantor M) → M.mem n M.omega → ∃ z, M.mem z (Cantor M) ∧
        Near M y n z ∧ InsideBox M (M.app F i) x z := by
  obtain ⟨L,N,I,ml,mn,mi,onto⟩ := h.basis
  obtain ⟨G,mg,eg⟩ := h.comp mi cf.1
  let Hit := fun j x => ∃ a n R z, M.atPair L j a ∧ M.atPair N j n ∧
    M.atPair G j R ∧ M.mem z (Cantor M) ∧ Near M a n z ∧ InsideBox M R x z
  have db : D2 M (fun j x => ¬ Hit j x) := by
    intro C j x hj hx
    apply Ctx.neg
    unfold Hit
    apply Ctx.ex
    apply Ctx.ex
    apply Ctx.ex
    apply Ctx.ex
    have a := Ctx.lift (Ctx.lift (Ctx.lift C.head))
    have n := Ctx.lift (Ctx.lift C.next.head)
    have R := Ctx.lift C.next.next.head
    have z := C.next.next.next.head
    have t := Ctx.lift (Ctx.lift (Ctx.lift (Ctx.lift hj)))
    exact Ctx.conj (Ctx.edge h (Ctx.const _ _) t a)
      (Ctx.conj (Ctx.edge h (Ctx.const _ _) t n)
        (Ctx.conj (Ctx.edge h (Ctx.const _ _) t R)
          (Ctx.conj (Ctx.mem z (Ctx.const _ _)) (Ctx.conj (nearDef M _ _ _ _ a n z)
            (h.insideDef _ _ _ _ R (Ctx.lift (Ctx.lift (Ctx.lift (Ctx.lift hx)))) z)))))
  have nb (j) (hj : M.mem j M.omega) : SmallOne M (fun x => ¬ Hit j x) := by
    intro x n hx hn
    obtain ⟨ha,ea⟩ := ml.2 _ hj
    obtain ⟨hl,el⟩ := mn.2 _ hj
    have thin := cf.2 _ (mi.2 _ hj).1
    rw [← eg _ hj] at thin
    obtain ⟨k,hk,nk,lk⟩ := h.upper hn hl
    obtain ⟨y,z,m,hy,hz,hm,km,xy,az,free⟩ := thin _ _ _ hx ha hk
    refine ⟨y,m,hy,hm,fun _ e => km _ (nk _ e),xy.cut nk,?_⟩
    intro w _ yw bad
    apply bad
    exact ⟨_,_,_,z,ea,el,(mg.2 _ hj).2,hz,az.cut lk,m,hm,
      fun _ _ u v e => free _ _ u v (yw.chain e)⟩
  obtain ⟨x,hx,_,good⟩ := h.singleAvoid db nb M.empty h.zero
  refine ⟨x,hx,?_⟩
  intro i hi y n _ hn
  obtain ⟨j,hj,ya,eq,ej⟩ := onto y n i hn hi
  obtain ⟨a,l,R,z,ea,el,er,hz,az,good'⟩ := Classical.byContradiction (good _ hj)
  rw [(h.map_eval ml ea).2] at ya
  rw [← (h.map_eval mn el).2,eq] at az
  rw [← (h.map_eval mg er).2,eg _ hj,ej] at good'
  exact ⟨z,hz,ya.chain az,good'⟩

end IU621
