import IU11121RowsTrialArray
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {R : V.obj} {side : Bool}

open IU11121 (PosRat RatLT)
variable {z₀ z₁ l₀ r₀ l₁ r₁ l₂ r₂ : V.obj}

variable {d₀ d₁ w₀ w₁ U₀ U₁ : V.obj}

variable {b' c' g' : V.obj}

theorem first_positive (std : StandardApp V) (P : Data V L Z b c d μ)
    (mg : V.Map g V.omega b)
    (ex : ∃ n, V.mem n V.omega ∧ V.app μ (V.app g n) ≠ V.empty) :
    ∃ n C, V.mem n V.omega ∧ IU11121.Positive V.toSets b μ C ∧ ProductClosed V Z c C ∧
      V.sub C (V.app g n) ∧ ∀ i, V.mem i n → IU11121.Disjoint V.toSets C (V.app g i) := by
  obtain ⟨H,h⟩ := V.cut V.omega (push μ (push g (V.env V.empty)))
    (fun z => ¬V.app (z 1) (V.app (z 2) (z 0)) = z 3) (by solveTree11121 std)
  change ∀ n, V.mem n H ↔ V.mem n V.omega ∧ V.app μ (V.app g n) ≠ V.empty at h
  obtain ⟨j,mj⟩ := ex
  obtain ⟨n,mn,min⟩ := V.laws.foundation H (nonempty_set ((h _).mpr mj))
  obtain ⟨num,ne⟩ := (h _).mp mn
  have emp := P.field ((P.led.1 _).mpr (local_empty V L Z))
  obtain ⟨R,rr⟩ := V.relate V.omega b (push n (push g (V.env V.empty)))
    (fun z => (V.mem (z 0) (z 2) → V.atPair (z 3) (z 0) (z 1)) ∧
      (¬V.mem (z 0) (z 2) → z 1 = z 4)) (by sets16410)
  change V.Rel V.omega b R (fun i u => (V.mem i n → V.atPair g i u) ∧ (¬V.mem i n → u = V.empty)) at rr
  obtain ⟨F,mf,ev⟩ := select rr (by
    intro i mi
    by_cases m : V.mem i n
    · exact ⟨_,(mg.2 _ mi).1,fun _ => (mg.2 _ mi).2,fun k => (k m).elim⟩
    exact ⟨_,emp,fun t => (m t).elim,fun _ => rfl⟩)
  obtain ⟨U,rd⟩ := V.cut Z (push V.omega (V.env F))
    (fun z => ∃ i, V.mem i (z 1) ∧ V.mem (z 0) (V.app (z 2) i)) (by solveTree11121 std)
  have un : IU11121.UnionSeq V.toSets F U := fun w =>
    (rd _).trans ⟨And.right,fun ⟨i,mi,m⟩ => ⟨P.sub (mf.2 _ mi).1 _ m,i,mi,m⟩⟩
  obtain ⟨mu,zero⟩ := null_sequence P.probability mf (by
    intro i mi
    by_cases k : V.mem i n
    · rw [← map_at mg ((ev _ mi).1 k)]
      exact Classical.byContradiction fun bad => min _ k ((h _).mpr ⟨mi,bad⟩)
    rw [(ev _ mi).2 k,P.empty]) un
  obtain ⟨A,pa,df⟩ := positive_excess P (mg.2 _ num).1 mu (fun s => ne (empty_bound (by rwa [zero] at s)))
  obtain ⟨C,cl,ca,pos⟩ := compact_part P pa
  refine ⟨n,C,num,pos,cl,fun _ m => ((df _).mp (ca _ m)).1,?_⟩
  intro i mi w mw hit
  have l := V.omega_ord.1 _ num _ mi
  apply ((df _).mp (ca _ mw)).2
  exact (un _).mpr ⟨i,l,(map_at mg ((ev _ l).1 mi)) ▸ hit⟩

theorem first_trial (std : StandardApp V) (P : Data V L Z b c d μ) (Q : Data V J X b' c' g' ν)
    (pos : IU11121.Positive V.toSets b μ S) (pa : IU11121.Positive V.toSets b' ν A)
    (tr : FreshTrials V J L f) :
    ∃ n C, V.mem n V.omega ∧ IU11121.Positive V.toSets b μ C ∧ ProductClosed V Z c C ∧
      V.sub C S ∧ (∀ w, V.mem w C → ∃ x, V.mem x A ∧ RowView V J (V.app f n) w x) ∧
        ∀ i w x, V.mem i n → V.mem w C → V.mem x A → ¬ RowView V J (V.app f i) w x := by
  obtain ⟨g,mg,arr⟩ := trial_array std P Q pos.1 pa.1 tr
  obtain ⟨n,C,mn,pc,cl,sub,no⟩ := first_positive std P mg (arr.hit P Q pos pa tr mg)
  have all (w) (m : V.mem w C) := (arr n mn w).mp (sub _ m)
  exact ⟨n,C,mn,pc,cl,fun _ m => (all _ m).1,fun _ m => (all _ m).2,
    fun i w x mi mw mx e => no i mi w mw ((arr i (V.omega_ord.1 _ mn _ mi) w).mpr
      ⟨(all _ mw).1,x,mx,e⟩)⟩

end
end IU11121.Spectra.FreshRows
