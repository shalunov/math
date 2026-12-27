import IU846ResidualCode
import IU822Baire

/-! Flatten one internal sequence of dense-open codes. Apply Baire
category once to obtain a common witness for every term. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU822Internal IU822Internal.Oracle IU822Internal.DiagProb
open IU842 (allY)
namespace IU846.Laws
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K g f F B w i x s : M}

def flattened (d : Data M) (g f p U : M) :=
  ∃ i j w, pairCode i j p ∧ ap f i w ∧ openCode d g w j U ∧ denseOpen U

theorem meetCodes (h : d.Inputs K) (ff : fn d.N (el d.C) f)
    (ok : ∀ i w, ap f i w → covering d g w) :
    ∃ x, E x d.C ∧ ∀ i w, ap f i w → allOpen d g w x := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf822 h.zf
  have u (p : M) (np : d.N p) : ∃! U, flattened d g f p U := by
    obtain ⟨i,j,pr⟩ := pairCode_surj z ((nat822 h.zf _).mpr np)
    obtain ⟨w,⟨_,iw⟩,_⟩ := ff.2 _ ((nat822 h.zf _).mp pr.1)
    obtain ⟨U,e,o'⟩ := ok _ _ iw j ((nat822 h.zf _).mp pr.2.1)
    refine ⟨U,⟨i,j,w,pr,iw,e,o'⟩,?_⟩
    rintro V ⟨k,l,v,pr',kv,ev,_⟩
    obtain ⟨rfl,rfl⟩ := pairCode.inj z pr pr'
    obtain rfl := apUnique ff iw kv
    exact h.zf.unique ev e
  obtain ⟨Y,ey⟩ := h.zf.power d.C
  have ty : ∀ p U, d.N p → flattened d g f p U → E U Y := by
    rintro p U _ ⟨_,_,_,_,_,e,_⟩
    exact (ey _).mpr (fun _ r => ((e _).mp r).1)
  obtain ⟨H,fh,eh⟩ := (zf842 h.zf).assign d.w (flattened d g f) (by lfm) (el Y) u ty
  have seq : sequenceIn H Y :=
    ⟨d.w,omega822 h.zf,(graph822 _ _ _).mpr (fn842.mp fh)⟩
  have dense (p U : M) (_ : nat p) (pu : app H p U) : denseOpen U := by
    obtain ⟨_,_,_,_,_,_,_,du⟩ := (eh _ _).mp ((app822 _ _ _).mp pu)
    exact du
  obtain ⟨r,br,_⟩ := zf_zeroBinary z (zero822 h.zf)
  obtain ⟨x,bx,_,meet⟩ := zf_meet_dense z seq dense br ((zero822 h.zf).nat z)
  refine ⟨x,(binary822 h _).mp bx,?_⟩
  intro i w iw j nj
  obtain ⟨p,pr⟩ := pairCode_total z ((nat822 h.zf _).mpr (apTyped ff.1 iw).1)
    ((nat822 h.zf _).mpr nj)
  obtain ⟨U,e,du⟩ := ok _ _ iw j nj
  have np := pr.2.2.1
  have pu := (eh _ _).mpr ⟨(nat822 h.zf _).mp np,i,j,w,pr,iw,e,du⟩
  exact ((e _).mp ((memDef _ _).mp (meet _ _ np ((app822 _ _ _).mpr pu)))).2

def accurate (d : Data M) (g f i w : M) :=
  covering d g w ∧ ∀ A, ap f i A → ∀ x, E x d.C → allOpen d g w x →
    ∀ y, ap d.q x y → (residual d A ↔ E y A)

theorem simultaneous (h : d.Inputs K) (ff : fn d.N (allY d.Y) f)
    (sides : ∀ A, IU841.sub A d.Y → ∃ B, comeager B ∧
       ∀ x, E x B → ∀ y, ap d.q x y → (residual d A ↔ E y A)) :
    ∃ y, E y d.Y ∧ ∀ i a, ap f i a → (residual d a ↔ E y a) := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨g,ig⟩ := (zf842 h.zf).countableHistory
  have t (i : M) (ni : d.N i) : ∃ w, E w d.C ∧ accurate d g f i w := by
    obtain ⟨A,⟨ay,ia⟩,_⟩ := ff.2 _ ni
    obtain ⟨B,cb,e⟩ := sides A ay
    obtain ⟨w,wc,cw,m⟩ := codeResidual h ig cb
    refine ⟨w,wc,cw,?_⟩
    intro a ia' x xc hits
    obtain rfl := apUnique ff ia ia'
    exact e x (m x xc hits)
  obtain ⟨F,fF,eF⟩ := realChoice h (R := accurate d g f) (by lfm) t
  obtain ⟨x,xc,go⟩ := meetCodes h fF (fun _ _ e => (eF _ _ e).1)
  obtain ⟨y,⟨yy,xy⟩,_⟩ := h.quotientMap.2 x xc
  refine ⟨y,yy,?_⟩
  intro i a ia
  obtain ⟨w,⟨_,iw⟩,_⟩ := fF.2 i (apTyped ff.1 ia).1
  exact (eF _ _ iw).2 _ ia _ xc (go _ _ iw) y xy

end IU846.Laws
