import IU11121RowsSeed
import IU11122AtomTierPrefixes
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


def Orthogonal (V : ZFCModel.{0}) (ν a d : V.obj) :=
  ∀ e, Intersection V.toSets a d e → V.app ν e = V.empty

theorem disjoint_mass (P : Data V j x b c f g) (mp : V.Map p V.omega b)
    (qpre : Prefixes V b p q) (mn : V.mem n V.omega)
    (orth : ∀ i, V.mem i n → Orthogonal V g (V.app p n) (V.app p i))
    (diff : Diff V.toSets (V.app p n) (V.app q n) t) :
    V.app g t = V.app g (V.app p n) := by
  let a := V.app p n
  have ma := (mp.2 _ mn).1
  obtain ⟨T,hT⟩ := V.relate V.omega b (push n (push p (push a (V.env V.empty))))
    (fun s => (V.mem (s 0) (s 2) → ∃ d,
      V.atPair (s 3) (s 0) d ∧ Intersection V.toSets (s 4) d (s 1)) ∧
      (¬ V.mem (s 0) (s 2) → s 1 = s 5)) (by unfold Intersection;sets16410)
  obtain ⟨v,mv,read⟩ := select hT (by
    intro i mi
    by_cases h : V.mem i n
    · obtain ⟨e,cap⟩ := intersection V.laws a (V.app p i)
      exact ⟨e,P.cap ma (mp.2 _ mi).1 cap,fun _ => ⟨_,(mp.2 _ mi).2,cap⟩,
        fun no => (no h).elim⟩
    exact ⟨V.empty,event_empty P.alg,fun m => (h m).elim,fun _ => rfl⟩)
  have instep (i) (hi : V.mem i n) : Intersection V.toSets a (V.app p i) (V.app v i) := by
    obtain ⟨d,e,cap⟩ := (read _ (V.omega_ord.1 _ mn _ hi)).1 hi
    change V.atPair p i d at e
    rw [map_at mp e]
    exact cap
  have out (i) (mi : V.mem i V.omega) (no : ¬ V.mem i n) :
      V.app v i = V.empty := (read i mi).2 no
  obtain ⟨e,me,un⟩ := union_event P.alg.2.1 mv
  have zero := (null_sequence P.probability mv (by
    intro i mi
    by_cases h : V.mem i n
    · exact orth _ h _ (instep i h)
    rw [out _ mi h,P.empty]) un).2
  have cap : Intersection V.toSets a (V.app q n) e := by
    intro z
    rw [un,(joined_iff (V := V) mp mn).mp (qpre.read mp _ mn)]
    constructor
    · rintro ⟨i,mi,hit⟩
      by_cases h : V.mem i n
      · obtain ⟨h₁,h₂⟩ := (instep i h z).mp hit
        exact ⟨h₁,i,h,h₂⟩
      rw [out i mi h] at hit
      exact (V.laws.empty_spec _ hit).elim
    rintro ⟨h,i,mi,m⟩
    exact ⟨i,V.omega_ord.1 _ mn _ mi,(instep i mi z).mpr ⟨h,m⟩⟩
  have dz : Diff V.toSets a e t := fun z => by rw [cap,diff];unfold a;tauto
  have sum := (difference_law P.probability ma me (fun _ h => ((cap _).mp h).1) dz).2
  rcases sum with h|h|h
  · exact h.2
  · exact h.1.trans (zero.symm.trans h.2)
  exact (h.1 zero).elim

theorem incompatible_tier (P : Data V j x b c f g) (mp : V.Map p V.omega b)
    (hm : 0 < M) (high : ∀ n, V.mem n V.omega → V.mem n (V.succ M.val) →
      V.mem (frac 1 M) (V.app g (V.app p n)))
    (apart : ∀ n i, V.mem n (V.succ M.val) → V.mem i n →
      Orthogonal V g (V.app p n) (V.app p i)) : False := by
  obtain ⟨q,pr⟩ := P.prefixes mp
  obtain ⟨u,mu,ap,_,dif⟩ := P.differences mp pr
  apply IU11122.no_heavy_list P.probability M hm mu ap
  intro n mn ns
  rw [disjoint_mass P mp pr mn (fun i mi => apart n i ns mi) (dif n mn)]
  exact high n mn ns

end
end IU11121.Spectra.FreshRows
