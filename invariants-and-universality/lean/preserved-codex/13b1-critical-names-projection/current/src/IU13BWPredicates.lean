import IU13BWAgreement

/-! Ground names and predicate agreement for an arbitrary extension
predicate, without restrictions on definability or ground origin. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}
open IU13B1.Large.Emb.Eval
variable {T U Y Z : (extension A g).obj}

def CorrectAt (A : Presentation P) {G : Set M.obj} (g : Generic P G)
    (T Y Z : (extension A g).obj) (V B δ : M.obj) :=
  ∃ S, (∀ y, (extension A g).mem y S ↔ Decode (extension A g) T
    (check A g V) (check A g B) (check A g δ) y) ∧
      ∀ y, (extension A g).mem y Z → ((extension A g).mem y S ↔ (extension A g).mem y Y)

def ReflectionAt (A : Presentation P) {G : Set M.obj} (g : Generic P G)
    (T Y K : (extension A g).obj) (V B δ D R κ : M.obj) :=
  ∀ a, (extension A g).mem a (check A g δ) → ∀ θ, M.Ordinal θ → room M δ θ →
    ∃ H N j, levels M θ H ∧ M.isTrans N ∧ Elementary M (M.app H θ) N j ∧
      M.mem κ (M.app H θ) ∧ (∀ i, M.mem i κ → M.app j i = i) ∧
      (extension A g).mem a (check A g (M.app j κ)) ∧
      Covers (extension A g) T (check A g N) ((extension A g).app K a) ∧
      (∀ x, M.mem x (M.app V κ) → M.app j x = x) ∧
      M.mem D (M.app H θ) ∧ M.app j D = D ∧ M.mem R (M.app H θ) ∧ M.app j R = R ∧
      M.mem V (M.app H θ) ∧ M.mem B (M.app H θ) ∧
      CorrectAt A g T Y ((extension A g).app K a) (M.app j V) (M.app j B) (M.app j δ)

theorem reflect_all (h : Inaccessible M δ) (v : levels M δ V) (m : M.Map f A.carrier b)
    (inj : M.InjOn f A.carrier) (d : M.mem b δ) (tf : LabelFilter A g f T)
    {K : (extension A g).obj} (w : levels (extension A g) (check A g δ) K)
    (k : M.mem κ δ) (up : UpTo A g T U V δ D R B κ)
    (u : ∀ x, M.mem x (M.app V δ) → ((extension A g).mem (check A g x) U ↔
      ∃ y, (extension A g).mem y Y ∧ Value (extension A g) T (check A g x) y)) :
    ReflectionAt A g T Y K V B δ D R κ := by
  intro a ha θ o r
  obtain ⟨c,hc,q⟩ := bounded_names A g h v m inj d tf w a ha
  obtain ⟨z,hz,rfl⟩ := (old_members A g _ _).mp ha
  obtain ⟨p,hp,cp,zp⟩ := Dom.above_both h hc hz
  obtain ⟨t,ht,kt,pt⟩ := Dom.above_both h k hp
  obtain ⟨H,N,j,fv,n,e,mk,fix,tj,incl,low,md,fd,mr,fr,mb,ev⟩ := up _ kt ht θ o (r.first o)
  have sub := h.1.1.2.1 _ ht _ pt
  have ct := sub _ cp
  have zt := sub _ zp
  have cv : Covers (extension A g) T (check A g (M.app V t))
      ((extension A g).app K (check A g z)) := by
    intro y hy
    obtain ⟨x,mx,lx⟩ := q y hy
    exact ⟨x,sub_image (base A g) (v.mono h.1.1 (below_top ht) ct) x mx,lx⟩
  refine ⟨H,N,j,fv,n,e,mk,fix,(old_iff A g _ _).mpr (e.map_trans n mk
    (h.1.1.2.1 _ k) _ tj _ zt),?_,low,md,fd,mr,fr,r.graph_mem o fv v,mb,?_⟩
  · intro y hy
    obtain ⟨x,mx,lx⟩ := cv y hy
    exact ⟨x,sub_image (base A g) incl x mx,lx⟩
  · exact image_decode A g v o r fv n e ht incl cv (fun x hx =>
      (u x (v.mono h.1.1 (at_top _ _) ht x hx)).symm.trans (ev x hx))

end IU13B1.SmallNames
