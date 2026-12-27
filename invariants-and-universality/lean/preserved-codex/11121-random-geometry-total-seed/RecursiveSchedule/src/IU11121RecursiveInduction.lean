import IU11121RecursiveRecord
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

theorem all_patterns (list : Lists V L) (rank : Ranked V C)
    (child : ∀ n m, V.atPair C n m → V.mem m V.omega)
    (base : ∀ t, V.mem t L → Same V T U V.empty t)
    (next : ∀ X n s t, V.sub X V.omega → Good V L T U X → V.mem n V.omega →
      (∀ m, V.atPair C n m → V.mem m X) →
      V.mem s L → V.mem t L → V.sub s X → Same V T U (V.adjoin s n) t) :
    Good V L T U V.omega := by
  obtain ⟨g,hg⟩ := V.cut (V.power V.omega) (push L (push T (V.env U)))
    (fun z => ∀ s t, V.mem s (z 1) → V.mem t (z 1) → V.sub s (z 0) →
      ∀ a, a = V.ordered s t → ∀ q, V.atPair (z 2) a q ↔ V.atPair (z 3) a q) (by sets16410)
  have test (X) : V.mem X g ↔ V.sub X V.omega ∧ Good V L T U X :=
    (hg _).trans (and_congr (V.laws.power_spec _ _) ⟨
      fun h _ _ hs ht e => h _ _ hs ht e _ rfl,
      fun h s t hs ht e a eq => by rw [eq]; exact h s t hs ht e⟩)
  have low (x) : V.sub V.empty x := fun _ h => (V.laws.empty_spec _ h).elim
  have nil := (test _).mpr ⟨low _,fun s t _ ht h => by
    rw [sub_eq (V := V) h (low _)]
    exact base _ ht⟩
  obtain ⟨X,mx,top⟩ := maximal (V := V) nil (fun _ _ => low _) (by
    intro c sub line ne
    refine (test _).mpr ⟨sup_le (sup_rule V c) (fun _ h => ((test _).mp (sub _ h)).1),?_⟩
    intro s t hs ht h
    obtain ⟨x,hx,sx⟩ := line_capture ((list _).mp hs) line ne h
    exact ((test _).mp (sub _ hx)).2 _ _ hs ht sx)
  obtain ⟨xw,gx⟩ := (test _).mp mx
  suffices V.sub V.omega X from fun _ _ hs ht h =>
    gx _ _ hs ht (join_sub (V := V) h this)
  intro j hj
  by_contra missing
  obtain ⟨H,hH⟩ := difference V.laws V.omega X
  obtain ⟨n,hn,minimal⟩ := rank H (fun _ m => ((hH _).mp m).1) ⟨_,(hH _).mpr ⟨hj,missing⟩⟩
  obtain ⟨nw,no⟩ := (hH _).mp hn
  have edges (m) (e : V.atPair C n m) : V.mem m X := by
    by_contra bad
    exact minimal _ e ((hH _).mpr ⟨child _ _ e,bad⟩)
  have add : V.mem (V.adjoin X n) g := by
    refine (test _).mpr ⟨fun z m => ((V.adjoin_iff _ _ _).mp m).elim (xw z) (fun e => e.symm ▸ nw),?_⟩
    intro s t hs ht sub
    by_cases ns : V.mem n s
    · obtain ⟨u,du⟩ := difference V.laws s (V.singleton n)
      have hu := list.sub hs (t := u) (fun _ m => ((du _).mp m).1)
      have ux : V.sub u X := by
        intro z hz
        obtain ⟨m,b⟩ := (du z).mp hz
        exact ((V.adjoin_iff _ _ _).mp (sub _ m)).resolve_right
          (mt (Forcing.singleton_iff V.laws _ _).mpr b)
      have eq : V.adjoin u n = s := by
        apply V.laws.ext
        intro z
        rw [V.adjoin_iff,du,Forcing.singleton_iff V.laws]
        by_cases e : z = n
        · subst z; tauto
        tauto
      exact eq ▸ next X n u t xw gx nw edges hu ht ux
    exact gx _ _ hs ht (fun z m => ((V.adjoin_iff _ _ _).mp (sub _ m)).resolve_right
      (fun e => ns (e ▸ m)))
  have eq := top _ add (fun _ m => (V.adjoin_iff _ _ _).mpr (.inl m))
  exact no (eq ▸ (V.adjoin_iff X n _).mpr (.inr rfl))

end
end IU11121.Spectra.Recursive
