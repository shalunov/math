import IU13BProjMissLocal

/-! One internal map from Cantor² × Baire to the finite-word tree space.
Its modulus depends only on the numbering of words. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {d R r x y a b n s t p q z X Y P Q : M.obj}
variable {F k W i j x' y' a' z' ℓ : M.obj}
variable {G T H : M.obj}

def MissAt (M : ZFCModel.{u}) (o F d k r x y a z : M.obj) :=
  ∀ i, M.mem i z ↔ ∃ q, M.mem q F ∧ M.atPair d q i ∧ ¬ Hit M o k r x y a q

theorem dMissAt (M : ZFCModel.{u}) (o F d k r x y a z : Nat) :
    M.D (fun u => MissAt M (u o) (u F) (u d) (u k) (u r) (u x) (u y) (u a) (u z)) := by
  unfold MissAt
  repeat first | apply dHit | apply D.atom | apply D.atPair | apply D.neg |
    apply D.both | apply D.some | apply D.iff | apply D.every

theorem bad_unique (h : BadTree M F d k r x y a z) (h' : BadTree M F d k r x y a z') :
    z = z' := M.laws.ext _ _ fun i => (h.2 i).trans (h'.2 i).symm

def MissMap (M : ZFCModel.{u}) (F d k r T G : M.obj) :=
  M.Map G T (M.power M.omega) ∧ ∀ x y a, real M x → real M y → M.Map a M.omega M.omega →
    BadTree M F d k r x y a (M.app G (M.ordered (M.ordered x y) a))

theorem miss_map (m : M.Map d F M.omega)
    (hp : M.Product (M.power M.omega) (M.power M.omega) P)
    (hy : Baire M Y) (ht : M.Product P Y T) (k r : M.obj) :
    ∃ G, MissMap M F d k r T G := by
  obtain ⟨V,e⟩ := M.relate T (M.power M.omega)
    (push M.omega (push F (push d (push k (M.env r)))))
    (fun v => ∃ x y a w, w = M.ordered x y ∧ v 0 = M.ordered w a ∧
      MissAt M (v 2) (v 3) (v 4) (v 5) (v 6) x y a (v 1)) (by
      repeat first | apply dMissAt | apply D.orderedEq | apply D.both | apply D.some)
  change M.Rel T (M.power M.omega) V (fun u z =>
    ∃ x y a w, w = M.ordered x y ∧ u = M.ordered w a ∧ MissAt M M.omega F d k r x y a z) at e
  obtain ⟨G,mG,g⟩ := select e fun u hu => by
    obtain ⟨w,a,mw,_,rfl⟩ := (ht _).mp hu
    obtain ⟨x,y,_,_,rfl⟩ := (hp _).mp mw
    obtain ⟨z,mz,hz⟩ := bad_tree m k r x y a
    exact ⟨z,mz,x,y,a,_,rfl,rfl,hz⟩
  refine ⟨G,mG,?_⟩
  intro x y a hx my ma
  have t' := (ht _).mpr ⟨_,_,(hp _).mpr ⟨x,y,hx,my,rfl⟩,(hy _).mpr ma,rfl⟩
  obtain ⟨_,_,_,_,rfl,h,l⟩ := g _ t'
  obtain ⟨q',rfl⟩ := ordered_inj (M := M) h
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) q'
  exact ⟨(mG.2 _ t').1,l⟩

theorem miss_reduction (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (hp : M.Product (M.power M.omega) (M.power M.omega) P)
    (hY : Baire M Y) (ht : M.Product P Y T) :
    ∃ H, M.Map H M.omega M.omega ∧ ∀ k r, ∃ G, MissMap M F d k r T G ∧
      (∀ x y a, real M x → real M y → M.Map a M.omega M.omega →
        (M.mem (M.app G (M.ordered (M.ordered x y) a)) W ↔
          ∀ b, M.Map b M.omega M.omega → Hit M M.omega k r x y a b)) ∧
      ∀ i, M.mem i M.omega → ∀ x y a x' y' a', real M x → real M y → M.Map a M.omega M.omega →
        real M x' → real M y' → M.Map a' M.omega M.omega →
        same M (M.app H i) x x' → same M (M.app H i) y y' → extendsAt M (M.app H i) a a' →
        same M i (M.app G (M.ordered (M.ordered x y) a)) (M.app G (M.ordered (M.ordered x' y') a')) := by
  obtain ⟨H,h,u⟩ := bad_modulus w m inj
  refine ⟨H,h,?_⟩
  intro k r
  obtain ⟨G,g⟩ := miss_map m hp hY ht k r
  refine ⟨G,g,fun _ _ _ hx hy ma => bad_wf_iff w m inj wf (g.2 _ _ _ hx hy ma),?_⟩
  intro i hi x y a x' y' a' hx hy ma hx' hy' ma' sx sy ea
  exact bad_local (u i hi) ma ma' sx sy ea (g.2 _ _ _ hx hy ma) (g.2 _ _ _ hx' hy' ma')

end IU13B.ModelBT.Wadge.Projective
