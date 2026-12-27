import IU846BlockPlay

/-! The ordinary block game gives a homogeneous cylinder for each
degree-saturated event. Finite changes spread this to all of Cantor
space modulo a coded meager set. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU822Internal IU822Internal.DiagProb
namespace IU846.Laws
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K A B x y n : M}

theorem inverseImage (h : d.Inputs K) (p : spec B (fun x => ∃ y, ap d.q x y ∧ E y A))
    (e : ap d.q x y) : E x B ↔ E y A := by
  refine (p _).trans ⟨?_,fun a => ⟨y,e,a⟩⟩
  rintro ⟨z,xz,za⟩
  exact apUnique h.quotientMap xz e ▸ za

theorem sides (h : d.Inputs K) (q : DegreeMap d) (A : M) :
    ∃ C, comeager C ∧ ∀ x, E x C → ∀ y, ap d.q x y → (residual d A ↔ E y A) := by
  have : Nonempty M := ⟨d.z⟩
  by_cases full : residual d A
  · obtain ⟨B,p,cb⟩ := full
    exact ⟨B,cb,fun _ a _ e => iff_of_true ⟨B,p,cb⟩ ((inverseImage h p e).mp a)⟩
  obtain ⟨B,p⟩ := pullSet h A
  have z := zf822 h.zf
  obtain ⟨s,b,hs,win⟩ := Game.determined z (ad822 h.zf h.ad) B
  obtain ⟨r,n,br,hn,fit⟩ := win.cylinder z hs
  have rc := (binary822 h _).mp br
  have nn := (nat822 h.zf _).mp hn
  have read (x y : M) (xc : E x d.C) (pa : patch d r n x y) (g : regularInput s y) :
      E x B ↔ ¬ zero b := by
    obtain ⟨u,⟨_,xu⟩,_⟩ := h.quotientMap.2 x xc
    obtain ⟨v,⟨_,yv⟩,_⟩ := h.quotientMap.2 y pa.1
    obtain rfl := sameDegree h q nn yv xu pa.2.2
    exact (inverseImage h p xu).trans ((inverseImage h p yv).symm.trans
      ((memDef _ _).symm.trans (win.read z hs g (fit _ pa.2.1))))
  have first : zero b := by
    by_contra second
    apply full
    refine ⟨B,p,patchResidual h rc nn ?_ (fun x y c a g => (read x y c a g).mpr second)⟩
    intro t tb
    obtain ⟨_,e,_⟩ := (p _).mp ((memDef _ _).mp tb)
    exact (binary822 h _).mpr (apTyped h.quotientMap.1 e).1
  obtain ⟨C,ec⟩ := (zf842 h.zf).sep d.C (fun x => ¬ E x B) (by fm)
  refine ⟨C,patchResidual (s := s) h rc nn ?_ ?_,?_⟩
  · exact fun _ e => (binary822 h _).mpr ((ec _).mp ((memDef _ _).mp e)).1
  · intro x y xc pa g
    exact (ec _).mpr ⟨xc,fun xb => (read x y xc pa g).mp xb first⟩
  · intro x e y xy
    exact iff_of_false full (fun a => ((ec _).mp e).2 ((inverseImage h p xy).mpr a))

theorem baireProbability (s : Setting d) (q : DegreeMap d) : ∃ p, BaireLaw d p := by
  obtain ⟨K,h⟩ := s.inputs
  exact indicator s (residualForm d) (fun _ ff => simultaneous h ff (fun a _ => sides h q a))

end IU846.Laws
