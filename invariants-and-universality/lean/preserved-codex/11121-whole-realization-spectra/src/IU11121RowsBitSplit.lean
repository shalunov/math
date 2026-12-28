import IU11121RowsMiddle
import IU11121FiniteInduction
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem bit_extend (m : V.Map a u V.two) (no : ¬ V.mem i u) (mb : V.mem b V.two) :
    ∃ f, V.Map f (V.adjoin u i) V.two ∧ V.app f i = b ∧
      ∀ j, V.mem j u → V.app f j = V.app a j := by
  obtain ⟨R,hR⟩ := V.relate (V.adjoin u i) V.two (push i (push b (V.env a)))
    (fun z => (z 0 = z 2 ∧ z 1 = z 3) ∨ (z 0 ≠ z 2 ∧ V.atPair (z 4) (z 0) (z 1))) (by sets16410)
  obtain ⟨f,mf,ev⟩ := select hR (by
    intro j mj
    by_cases ji : j = i
    · exact ⟨_,mb,.inl ⟨ji,rfl⟩⟩
    have ju := ((V.adjoin_iff _ _ _).mp mj).resolve_right ji
    exact ⟨_,(m.2 _ ju).1,.inr ⟨ji,(m.2 _ ju).2⟩⟩)
  refine ⟨f,mf,((ev _ ((V.adjoin_iff _ _ _).mpr (.inr rfl))).resolve_right (fun h => h.1 rfl)).2,?_⟩
  intro j mj
  exact (map_at m ((ev _ ((V.adjoin_iff _ _ _).mpr (.inl mj))).resolve_left
    (fun h => no ((show j = i from h.1) ▸ mj))).2).symm

theorem split_bits (alg : Algebra V j x b) (fin : FiniteSubset V.toSets u j)
    (ij : V.mem i j) (no : ¬ V.mem i u) (m : V.Map a u V.two)
    (h : Cylinder V.toSets x u a e) :
    ∃ f g l r, V.Map f (V.adjoin u i) V.two ∧ V.Map g (V.adjoin u i) V.two ∧
      Cylinder V.toSets x (V.adjoin u i) f l ∧ Cylinder V.toSets x (V.adjoin u i) g r ∧
      V.mem l b ∧ V.mem r b ∧ Disjoint V.toSets l r ∧ UnionOf V.toSets l r e := by
  have fn : FiniteSubset V.toSets (V.adjoin u i) j :=
    ⟨fun z mz => ((V.adjoin_iff _ _ _).mp mz).elim (fin.1 z) (fun eq => eq.symm ▸ ij),
      finite_adjoin (M := V) fin.2 no⟩
  obtain ⟨f,mf,bf,ef⟩ := bit_extend m no ((two_iff V.laws _).mpr (.inl rfl))
  obtain ⟨g,mg,bg,eg⟩ := bit_extend m no ((two_iff V.laws _).mpr (.inr rfl))
  obtain ⟨l,ml,hl,_⟩ := cylinder alg fn mf
  obtain ⟨r,mr,hr,_⟩ := cylinder alg fn mg
  have read (F t) (eq : ∀ j, V.mem j u → V.app F j = V.app a j)
      (c : Cylinder V.toSets x (V.adjoin u i) F t) (z) :
      V.mem z t ↔ V.mem z e ∧ V.app z i = V.app F i := by
    rw [c,h]
    refine ⟨fun ⟨mx,ev⟩ => ⟨⟨mx,fun j mj => (ev _ ((V.adjoin_iff _ _ _).mpr (.inl mj))).trans
      (eq _ mj)⟩,ev _ ((V.adjoin_iff _ _ _).mpr (.inr rfl))⟩,?_⟩
    rintro ⟨⟨mx,ev⟩,hi⟩
    refine ⟨mx,fun j mj => ?_⟩
    rcases (V.adjoin_iff _ _ _).mp mj with m|rfl
    · exact (ev _ m).trans (eq _ m).symm
    exact hi
  refine ⟨f,g,l,r,mf,mg,hl,hr,ml,mr,?_,?_⟩
  · intro z mz nz
    exact one_ne V.laws (bg.symm.trans ((((read _ _ eg hr _).mp nz).2.symm.trans
      ((read _ _ ef hl _).mp mz).2).trans bf))
  intro z
  rw [read _ _ ef hl,read _ _ eg hr,bf,bg]
  exact ⟨fun me => ((two_iff V.laws _).mp (((alg.1 _).mp ((h _).mp me).1).2 _ ij).1).imp
    (And.intro me) (And.intro me),fun m => m.elim And.left And.left⟩

theorem half_unique (ca : Cut V.toSets a) (cd : Cut V.toSets d) (cz : Cut V.toSets z)
    (aa : Add V.toSets a a z) (dd : Add V.toSets d d z) : a = d := by
  rcases cut_total ca cd with l|l
  · exact V.laws.ext _ _ fun i => ⟨l i,sum_reversal ca ca cd cd cz aa dd l i⟩
  exact V.laws.ext _ _ fun i => ⟨sum_reversal cd cd ca ca cz dd aa l i,l i⟩

end
end IU11121.Spectra.FreshRows
