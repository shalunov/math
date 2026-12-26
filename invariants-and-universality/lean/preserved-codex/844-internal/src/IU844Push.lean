import IU844Pullback
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c C B₀ D f g h U V X Y A B E s x y μ ρ : M}
set_option maxHeartbeats 24000000
set_option maxRecDepth 7100

def PushLaw (D f μ ρ : M) : Prop :=
  Graph ρ D ∧ ∀ A X v, A ∈ᵐ D → Preimage f A X → (App ρ A v ↔ App μ X v)

theorem LawMap.pushGraph (map : LawMap c C B₀ D f) (zf : ZF M) (law : FiniteLaw w c B₀ μ) :
    ∃ ρ, PushLaw D f μ ρ := by
  let R := fun A v => ∃ X, Preimage f A X ∧ App μ X v
  have dr : Internal₂ R := by
    intro α x y hx hy
    unfold R
    repeat' first | apply FO.preimage | in_step
  have tt : ∀ A, A ∈ᵐ D → ∃! v, R A v := by
    intro A ad
    obtain ⟨X,p⟩ := zf.preimage map.1.1 A
    obtain ⟨v,xv⟩ := law.2.1.total (map.2 A X ad p)
    refine ⟨v,⟨X,p,xv⟩,?_⟩
    rintro u ⟨Y,q,yu⟩
    obtain rfl := p.unique q zf
    exact law.2.1.unique yu xv
  obtain ⟨ρ,g,rep⟩ := zf.graphOf _ D dr tt
  refine ⟨ρ,g,?_⟩
  intro A X v ad p
  rw [rep A v]
  refine ⟨?_,fun xv => ⟨ad,X,p,xv⟩⟩
  rintro ⟨_,Y,q,yv⟩
  obtain rfl := p.unique q zf
  exact yv

theorem PushLaw.add (p : PushLaw D f μ ρ) (zf : ZF M)
    (map : LawMap c C B₀ D f) (law : FiniteLaw w c B₀ μ)
    {A B U a b u : M} (ad : A ∈ᵐ D) (bd : B ∈ᵐ D)
    (dis : Disj A B) (un : Union A B U) (aa : App ρ A a) (bb : App ρ B b)
    (uu : App ρ U u) : RSum w a b u := by
  obtain ⟨X,px⟩ := zf.preimage map.1.1 A
  obtain ⟨Y,py⟩ := zf.preimage map.1.1 B
  obtain ⟨V,pv⟩ := zf.preimage map.1.1 U
  have dis' : Disj X Y := by
    intro x xx xy
    obtain ⟨l,la,xl⟩ := (px x).1 xx
    exact dis l la ((py.iff_of_app map.1 xl).1 xy)
  have un' : Union X Y V := by
    intro x
    rw [pv x,px x,py x]
    constructor
    · rintro ⟨y,yu,xy⟩
      exact ((un y).1 yu).imp (fun h => ⟨y,h,xy⟩) (fun h => ⟨y,h,xy⟩)
    · rintro (⟨y,ya,xy⟩|⟨y,yb,xy⟩)
      · exact ⟨y,(un y).2 (.inl ya),xy⟩
      · exact ⟨y,(un y).2 (.inr yb),xy⟩
  exact law.2.2.2.2.1 X Y V a b u (map.2 _ _ ad px) (map.2 _ _ bd py) dis' un'
    ((p.2 _ _ _ ad px).1 aa) ((p.2 _ _ _ bd py).1 bb) ((p.2 _ _ _ (p.1.domain uu) pv).1 uu)

theorem PushLaw.cont (p : PushLaw D f μ ρ) (zf : ZF M)
    (map : LawMap c C B₀ D f) (law : FiniteLaw w c B₀ μ)
    {g U u : M} (mg : Maps g w D) (ig : Increasing w g) (gu : SeqUnion w g U)
    (uu : App ρ U u) (r : M) :
    r ∈ᵐ u ↔ ∃ i A b, i ∈ᵐ w ∧ App g i A ∧ App ρ A b ∧ r ∈ᵐ b := by
  obtain ⟨h,ph⟩ := zf.pulled map.1 mg.1
  have mh : Maps h w B₀ := by
    refine ⟨ph.1,?_⟩
    intro i X iw hx
    obtain ⟨A,ga⟩ := mg.1.total iw
    exact map.2 A X (mg.2 i A iw ga) (ph.2 i A X ga hx)
  obtain ⟨V,hv,_⟩ := law.1.2.2.2 h mh
  have vu := (p.2 U V u (p.1.domain uu) (ph.union mg.1 gu hv)).1 uu
  rw [law.2.2.2.2.2 h V u mh (ph.inc mg.1 ig) hv vu r]
  constructor
  · rintro ⟨i,X,b,iw,hx,xb,rb⟩
    obtain ⟨A,ga⟩ := mg.1.total iw
    exact ⟨i,A,b,iw,ga,(p.2 A X b (mg.2 i A iw ga) (ph.2 i A X ga hx)).2 xb,rb⟩
  · rintro ⟨i,A,b,iw,ga,ab,rb⟩
    obtain ⟨X,hx⟩ := mh.1.total iw
    exact ⟨i,X,b,iw,hx,(p.2 A X b (mg.2 i A iw ga) (ph.2 i A X ga hx)).1 ab,rb⟩


theorem LawMap.push (map : LawMap c C B₀ D f) (zf : ZF M) (sig : SigmaAlgebra w C D)
    (law : FiniteLaw w c B₀ μ) : ∃ ρ, FiniteLaw w C D ρ ∧ PushLaw D f μ ρ := by
  obtain ⟨ρ,p⟩ := map.pushGraph zf law
  refine ⟨ρ,⟨sig,p.1,?_,?_,?_,?_⟩,p⟩
  · intro A v ad av
    obtain ⟨X,px⟩ := zf.preimage map.1.1 A
    exact law.2.2.1 X v (map.2 A X ad px) ((p.2 A X v ad px).1 av)
  · intro A v e av
    have pre : Preimage f A A := fun x =>
      ⟨fun h => absurd h (e x),fun ⟨y,h,_⟩ => absurd h (e y)⟩
    exact law.2.2.2.1 A v e ((p.2 A A v (p.1.domain av) pre).1 av)
  · exact fun _ _ _ _ _ _ => p.add zf map law
  · exact fun _ _ _ => p.cont zf map law

theorem BorelMap.probability (map : BorelMap c D f) (zf : ZF M) (bor : Borel w c D)
    (law : FiniteLaw w c D μ) (one : MassOne w c μ) :
    ∃ ρ, BorelProbability w c ρ ∧ PushLaw D f μ ρ := by
  obtain ⟨ρ,lr,p⟩ := LawMap.push map zf bor.1 law
  obtain ⟨o,co,unit⟩ := one
  exact ⟨ρ,⟨⟨D,bor,lr⟩,o,(p.2 c c o law.1.1 map.1.pre_full).2 co,unit⟩,p⟩

end IU844
