import IU844Determinacy
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
attribute [local instance] donorStructure
variable {z o w c b C Y q f g m x y a t d h j n i s v p D X E U F K r A T B V k ρ τ ε : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3800000


/-- f sends subsets to their binary characteristic functions. -/
structure CantorIso (w C c f g : M) : Prop where
  power : Power w C
  dec : Maps f C c
  enc : Maps g c C
  inv : ∀ x y, App f x y ↔ App g y x
  prefixEq : ∀ x y a b n, App f x a → App f y b → n ∈ᵐ w →
    (IU842.agrees n x y ↔ PrefixEq a b n)

theorem Marked.agrees (mx : Marked w b z o X x) (my : Marked w b z o Y y)
    (sub : Sub n w) : IU842.agrees n X Y ↔ PrefixEq x y n := by
  constructor
  · intro ag i hi k
    obtain ⟨ix,ix'⟩ := mx.2 i (sub i hi)
    obtain ⟨iy,iy'⟩ := my.2 i (sub i hi)
    have h : ∃ v, App x i v ∧ App y i v := by
      by_cases u : i ∈ᵐ X
      · exact ⟨o,ix.1 u,iy.1 ((ag i hi).1 u)⟩
      · exact ⟨z,ix'.1 u,iy'.1 (fun t => u ((ag i hi).2 t))⟩
    obtain ⟨v,p,q⟩ := h
    exact ⟨fun r => mx.1.1.unique p r ▸ q,fun r => my.1.1.unique q r ▸ p⟩
  · exact fun eq i hi => ((mx.2 _ (sub i hi)).1.trans (eq _ hi o)).trans (my.2 _ (sub i hi)).1.symm

theorem Bridge.iso (Lk : Bridge z w) (hc : Cantor w c) : ∃ C f g, CantorIso w C c f g := by
  obtain ⟨b,⟨e,o,ez,so,sb⟩,cb⟩ := hc
  obtain ⟨C,pc⟩ := Lk.zf.power w
  obtain ⟨f,gf,rep⟩ := Lk.zf.graphOf _ C (FO.marked w b e o) (fun X _ => Lk.zf.marked w X so sb)
  have mf : Maps f C c := ⟨gf,fun X s _ fs => (cb _).2 ((rep X s).1 fs).2.1⟩
  have dr : Internal₂ (fun x X => App f X x) := fun hx hX => FO.app (FO.const f) hX hx
  have tot : ∀ x, x ∈ᵐ c → ∃! X, App f X x := by
    intro x xc
    obtain ⟨X,sx,r⟩ := ((cb x).1 xc).bits Lk.zf ez so sb
    refine ⟨X,(rep X x).2 ⟨(pc X).2 sx,r⟩,?_⟩
    intro Y fy
    obtain ⟨yc,s⟩ := (rep Y x).1 fy
    have sy := (pc Y).1 yc
    refine Lk.zf.ext _ _ (fun i => ⟨fun t => ?_,fun t => ?_⟩)
    · exact (r.2 i (sy i t)).1.2 ((s.2 i (sy i t)).1.1 t)
    · exact (s.2 i (sx i t)).1.2 ((r.2 i (sx i t)).1.1 t)
  obtain ⟨g,gg,inv⟩ := Lk.zf.graphOf _ c dr tot
  refine ⟨C,f,g,pc,mf,⟨gg,fun i v _ h => gf.domain ((inv i v).1 h).2⟩,?_,?_⟩
  · intro x y
    exact ⟨fun xy => (inv y x).2 ⟨mf.2 _ _ (gf.domain xy) xy,xy⟩,fun yx => ((inv y x).1 yx).2⟩
  · intro X Y x y n fx fy nw
    exact ((rep _ _).1 fx).2.agrees ((rep _ _).1 fy).2 (Lk.zf.natSub Lk.hw nw)

theorem Bridge.sigma (Lk : Bridge z w) (C : M) : ∃ E, (∀ x, x ∈ᵐ E ↔ IU842.bor w C x) ∧
    GeneratedBy w C E (IU842.opens w C) := by
  obtain ⟨E,dom,sig,least⟩ := Lk.donor.borelSet C
  refine ⟨E,dom,⟨sig.2.1 _ (Lk.donor.openFull C),sig.1,?_,?_⟩,sig.2.1,?_⟩
  · intro a h
    obtain ⟨u,e,d⟩ := sig.2.2.1 a h
    exact ⟨u,d,e⟩
  · intro t mt
    obtain ⟨u,e,d⟩ := sig.2.2.2 t (mt.fn (fun _ => Iff.rfl) (fun _ => Iff.rfl))
    exact ⟨u,d,e⟩
  · intro D sd op
    refine least D ⟨sd.2.1,op,?_,?_⟩
    · intro a h
      obtain ⟨u,d,e⟩ := sd.2.2.1 a h
      exact ⟨u,e,d⟩
    · intro t mt
      obtain ⟨u,d,e⟩ := sd.2.2.2 t (fromFn mt (fun _ => Iff.rfl) (fun _ => Iff.rfl))
      exact ⟨u,e,d⟩


end IU844
