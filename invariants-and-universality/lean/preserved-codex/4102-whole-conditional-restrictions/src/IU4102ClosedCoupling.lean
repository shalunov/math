import IU4102PrefixCoupling
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o e N X p k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D₀ D₂ P u v : V}

/-- The required common prefix and both prescribed split rows persist
at every stream approximated by members of the coupling. -/
theorem PrefixCoupling.closed (H : ZF V) (hw : omega w) (ha : ord a)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (prod : StreamProduct w u v) (chart : PhysicalChart w a I z o N X p)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (pc : PrefixCoupling w u v p k V₀ V₁ D₀ D₂ P)
    (ka : k ∈ a) (dx : D₀ ∈ X) (tx : D₂ ∈ X) : ClosedCodes w P := by
  refine ⟨fun r rp => ((pc r).mp rp).1,?_⟩
  intro r gr approx
  obtain ⟨x,rx⟩ := total prod.fst gr
  obtain ⟨s,rs⟩ := total prod.snd gr
  obtain ⟨A,xa⟩ := total chart.fn (typed prod.fst rx).2
  obtain ⟨Y,sy⟩ := total full.graphs.1 (typed prod.snd rs).2
  obtain ⟨Z,sz⟩ := total full.graphs.2 (typed prod.snd rs).2
  have ax := (typed chart.fn xa).2
  have yx := (typed full.graphs.1 sy).2
  have zx := (typed full.graphs.2 sz).2
  have hit (d : V) (dw : d ∈ w) : ∃ A' Y' Z', A' ∈ X ∧ Y' ∈ X ∧ Z' ∈ X ∧
      Near w I z o N d A' A ∧ Near w I z o N d Y' Y ∧ Near w I z o N d Z' Z ∧
      RawBelow A' Y' k ∧ SameSplit k D₀ Y' ∧ SameSplit k D₂ Z' := by
    obtain ⟨r',rp,word⟩ := approx d dw
    obtain ⟨_,x',s',A',Y',Z',rx',rs',xa',sy',sz',req⟩ := (pc r').mp rp
    obtain ⟨xx,ss⟩ := (prod.prefixEq _ _ _ _ _ _ _ rx' rs' rx rs dw).mp word
    obtain ⟨ny,nz⟩ := full.keep _ _ _ _ _ _ _ sy' sz' sy sz dw ss
    exact ⟨A',Y',Z',(typed chart.fn xa').2,(typed full.graphs.1 sy').2,
      (typed full.graphs.2 sz').2,(chart.openCylinder H hw num bank xa' ax d).mpr
        ⟨x,xa,xx⟩,ny,nz,req⟩
  have self {D : V} (h : D ∈ X) (d : V) : Near w I z o N d D D := by
    intro _ _ _ _ _ _ _ _ l b
    cases ((chart.space D).mp h).cellUnique l b
    exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩
  refine (pc r).mpr ⟨gr,x,s,A,Y,Z,rx,rs,xa,sy,sz,?_,?_,?_⟩
  · intro l lk
    apply chart.equalAtLimit H hw num bank (ha.1 k ka l lk) ax yx
    intro d dw
    obtain ⟨A',Y',_,a',y',_,na,ny,_,low,_⟩ := hit d dw
    exact ⟨A',Y',a',y',na,ny,low l lk⟩
  · apply chart.equalAtLimit H hw num bank ka dx yx
    intro d dw
    obtain ⟨_,Y',_,_,y',_,_,ny,_,_,left,_⟩ := hit d dw
    exact ⟨D₀,Y',dx,y',self dx d,ny,left⟩
  apply chart.equalAtLimit H hw num bank ka tx zx
  intro d dw
  obtain ⟨_,_,Z',_,_,z',_,_,nz,_,_,right⟩ := hit d dw
  exact ⟨D₂,Z',tx,z',self tx d,nz,right⟩

#print axioms PrefixCoupling.closed

end IU4102.Native
