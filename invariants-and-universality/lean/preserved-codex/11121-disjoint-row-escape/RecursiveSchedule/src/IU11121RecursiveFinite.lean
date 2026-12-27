import IU11121RecursiveSupport
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

def Lists (V : ZFCModel.{0}) (L : V.obj) :=
  ∀ s, V.mem s L ↔ FiniteSubset V.toSets s V.omega

theorem line_capture (fin : FiniteSubset V.toSets s V.omega)
    (line : Line V c) (ne : ∃ t, V.mem t c) (sub : V.sub s (V.sUnion c)) :
    ∃ t, V.mem t c ∧ V.sub s t := by
  obtain ⟨B,hB⟩ := V.cut (V.power V.omega) (push c (V.env (V.sUnion c)))
    (fun z => V.sub (z 0) (z 2) → ∃ t, V.mem t (z 1) ∧ V.sub (z 0) t) (by sets16410)
  have read (a) : V.mem a B ↔ V.sub a V.omega ∧
      (V.sub a (V.sUnion c) → ∃ t, V.mem t c ∧ V.sub a t) :=
    (hB _).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)
  have nil (t) : V.sub V.empty t := fun _ h => (V.laws.empty_spec _ h).elim
  obtain ⟨u,mu⟩ := ne
  refine ((read _).mp (finite_induction B ((read _).mpr ⟨nil _,fun _ => ⟨u,mu,nil _⟩⟩)
    ?_ fin)).2 sub
  intro t i ft hi _ mt
  refine (read _).mpr ⟨fun z m =>
    ((V.adjoin_iff _ _ _).mp m).elim (ft.1 z) (fun e => e.symm ▸ hi),?_⟩
  intro h
  obtain ⟨a,ha,ta⟩ := ((read _).mp mt).2 (fun _ l => h _ ((V.adjoin_iff _ _ _).mpr (.inl l)))
  obtain ⟨b,hb,ib⟩ := (sup_rule V c _).mp (h _ ((V.adjoin_iff _ _ _).mpr (.inr rfl)))
  rcases line a b ha hb with ab|ba
  · exact ⟨b,hb,fun z m => ((V.adjoin_iff _ _ _).mp m).elim
      (fun h => ab _ (ta _ h)) (fun e => e.symm ▸ ib)⟩
  exact ⟨a,ha,fun z m => ((V.adjoin_iff _ _ _).mp m).elim (ta z) (fun e => e.symm ▸ ba _ ib)⟩

theorem finite_bound (fin : FiniteSubset V.toSets s V.omega) :
    ∃ n, V.mem n V.omega ∧ V.sub s n := by
  have line : Line V V.omega := by
    intro a b ha hb
    rcases V.omega_ord.2.2 a b ha hb with rfl|h|h
    · exact .inl (fun _ m => m)
    · exact .inl (V.omega_ord.2.1 _ hb _ h)
    exact .inr (V.omega_ord.2.1 _ ha _ h)
  exact line_capture fin line ⟨_,V.laws.infinity.1.1⟩ (fun x hx =>
    (sup_rule V _ _).mpr ⟨_,V.laws.infinity.1.2 _ (fin.1 _ hx),(V.mem_succ _ _).mpr (.inr rfl)⟩)

theorem small_power (hn : V.mem n V.omega) : V.AtMost (V.power n) V.omega := by
  obtain ⟨X,sx⟩ := V.map_space n V.two
  obtain ⟨l,hl,eq⟩ := finite_space (finite_num V hn) sx
  obtain ⟨T,hT⟩ := V.relate (V.power n) X (push n (V.env V.one))
    (fun z => ∀ i, V.mem i (z 2) → (V.mem i (z 0) ↔ V.atPair (z 1) i (z 3)))
    (by sets16410)
  refine ZFCModel.trans (disjoint_codes hT ?_ ?_)
    (ZFCModel.trans (small_of_equinum eq) (sub_bound (V.omega_ord.1 _ hl)))
  · intro s _
    obtain ⟨r,hr⟩ := V.relate n V.two (push s (V.env V.one))
      (fun z => V.mem (z 0) (z 2) ↔ z 1 = z 3) (by sets16410)
    obtain ⟨f,mf,val⟩ := select hr (by
      intro i _
      by_cases m : V.mem i s
      · exact ⟨_,(Forcing.two_iff V.laws _).mpr (.inr rfl),iff_of_true m rfl⟩
      exact ⟨_,(Forcing.two_iff V.laws _).mpr (.inl rfl),
        iff_of_false m (Ne.symm (Forcing.one_ne V.laws))⟩)
    refine ⟨f,(sx _).mpr mf,fun i hi => (val i hi).trans ?_⟩
    exact ⟨fun h => (show V.app f i = V.one from h) ▸ (mf.2 _ hi).2,fun h => map_at mf h⟩
  intro a b f ha hb _ h l
  apply V.laws.ext
  intro i
  exact ⟨fun m => (l i ((V.laws.power_spec _ _).mp ha _ m)).mpr
    ((h i ((V.laws.power_spec _ _).mp ha _ m)).mp m),
    fun m => (h i ((V.laws.power_spec _ _).mp hb _ m)).mpr
    ((l i ((V.laws.power_spec _ _).mp hb _ m)).mp m)⟩

theorem lists (V : ZFCModel.{0}) : ∃ L, Lists V L ∧ V.AtMost L V.omega := by
  obtain ⟨L,hL⟩ := V.cut (V.power V.omega) (V.env V.omega)
    (fun z => ∃ n, V.mem n (z 1) ∧ V.Equinum (z 0) n) (by sets16410)
  have hl : Lists V L := fun s => (hL _).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)
  obtain ⟨T,hT⟩ := V.relate V.omega L (V.env L) (fun z => V.sub (z 1) (z 0)) (by sets16410)
  refine ⟨L,hl,cover_bound (r := T) ⟨V.omega_card,.inl rfl⟩ (V.refl_bound _) ?_ ?_⟩
  · intro s hs
    obtain ⟨n,m,sub⟩ := finite_bound ((hl _).mp hs)
    exact ⟨n,m,(rel_all hT _ _).mpr ⟨m,hs,sub⟩⟩
  intro n hn b hb
  exact ZFCModel.trans (sub_bound fun x m =>
    (V.laws.power_spec _ _).mpr ((rel_all hT _ _).mp ((hb _).mp m).2).2.2)
    (small_power hn)

end
end IU11121.Spectra.Recursive
