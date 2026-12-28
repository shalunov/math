import IU11121RowsAtomInEvent
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem standard_events (bi : BorelI V.toSets i b) (std : Standard V.toSets i b y c)
    (prod : Product V.toSets i b i b p d) (out : Product V.toSets i b y c w e) :
    V.AtMost e d := by
  obtain ⟨u,v,mu,mv,back⟩ := standard_retract bi std
  obtain ⟨h,mh,rd⟩ := vertical_map prod out mv
  obtain ⟨T,hT⟩ := V.relate e d (push p (V.env h))
    (fun z => Pull V (z 2) (z 3) (z 0) (z 1)) (by unfold Pull; sets16410)
  apply disjoint_codes hT
  · intro a ma
    obtain ⟨t,mt,pre⟩ := mh.2 _ ma
    exact ⟨_,mt,(pull_iff mh.1).mpr pre⟩
  · intro a z t ma mz _ pa pz
    have ha := (pull_iff (a := a) (s := t) mh.1).mp pa
    have hz := (pull_iff (a := z) (s := t) mh.1).mp pz
    apply V.laws.ext
    intro q
    by_cases m : V.mem q w
    · obtain ⟨x,j,mx,mj,rfl⟩ := (out.1 _).mp m
      have uj := (mu.1.2 _ mj).1
      have eq := (ha (V.ordered x (V.app u j))).symm.trans (hz _)
      rw [and_iff_right ((prod_mem prod.1).mpr ⟨mx,uj⟩),and_iff_right
        ((prod_mem prod.1).mpr ⟨mx,uj⟩),rd _ _ mx uj,back _ mj] at eq
      exact eq
    have al := sigma_field out.2.1
    exact iff_of_false (fun h => m (field_sub al ma _ h)) (fun h => m (field_sub al mz _ h))

theorem event_cardinal (law : Law V i b μ p d ρ) (std : Standard V.toSets i b y c)
    (out : Product V.toSets i b y c w e) :
    ∃ k, V.Card k ∧ V.AtMost e k ∧ ∀ a, V.mem a b → V.app μ a ≠ V.empty → V.AtMost k a := by
  have pr := law.1.2.1
  have big : ¬ V.AtMost i V.omega := fun h =>
    probability_full pr (countable_null law.1.1 pr (law_atomless law) (fun _ m => m) h).2
  obtain ⟨k,inf,ik,ki⟩ := large_card big
  have pk := ZFCModel.trans (full_continuum law pr.1.2.1 rfl) ik
  refine ⟨_,inf.1,ZFCModel.trans (standard_events law.1.1 std law.2.1 out)
    (plane_size law.1.1 law.2.1 inf pk),?_⟩
  exact fun _ ma pos => ZFCModel.trans ki
    (interval_size law.1.1.1 (positive_continuum law ma pos))

def ChoiceAtom (V : ZFCModel.{0}) (Q x z o : V.obj) :=
  ∃ ν t, V.atPair Q x ν ∧ (∀ u, V.mem u t ↔ u = z) ∧ ¬ V.atPair ν t o

theorem choice_atom_iff (bi : BorelI V.toSets i b) (std : Standard V.toSets i b y c)
    (ker : Kernel V.toSets i b y c Q) (mx : V.mem x i) (mz : V.mem z y) :
    ChoiceAtom V Q x z V.empty ↔ V.app (V.app Q x) (V.singleton z) ≠ V.empty := by
  obtain ⟨_,mQ⟩ := ker.1
  obtain ⟨_,mν⟩ := (ker.2.1 x mx).2.1
  constructor
  · rintro ⟨ν,t,hq,eq,no⟩ zero
    apply no
    have e := V.laws.ext t (V.singleton z) fun u => (eq _).trans (singleton_iff V.laws _ _).symm
    rw [← map_at mQ hq,e,← zero]
    exact (mν.2 _ (standard_singleton bi std mz)).2
  exact fun pos => ⟨_,_,(mQ.2 _ mx).2,singleton_iff V.laws _,fun h => pos (map_at mν h)⟩

end
end IU11121.Spectra.FreshRows
