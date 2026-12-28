import IU11121RowsCheckedWeight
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
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

theorem trimmed_volume (wx : WordTickets V κ N T f s k X) (wy : WordTickets V κ N T u s k Y)
    (ev : ∀ v, V.mem v T → V.sub h (V.app v k) → V.app u v = V.app f v) :
    weightBelow V X h = weightBelow V Y h := by
  obtain ⟨A,aa⟩ := below_exists V X h
  obtain ⟨B,bb⟩ := below_exists V Y h
  have ab : A = B := by
    apply V.laws.ext
    intro z
    constructor
    · intro mz
      obtain ⟨v,i,ch,mi,rfl⟩ := (wx _).mp ((aa _).mp mz).1
      have le := ((below_pair aa).mp mz).2
      exact (below_pair bb).mpr ⟨(wy _).mpr ⟨v,i,ch,(ev _ ch.1 le).symm ▸ mi,rfl⟩,le⟩
    intro mz
    obtain ⟨v,i,ch,mi,rfl⟩ := (wy _).mp ((bb _).mp mz).1
    have le := ((below_pair bb).mp mz).2
    exact (below_pair aa).mpr ⟨(wx _).mpr ⟨v,i,ch,(ev _ ch.1 le) ▸ mi,rfl⟩,le⟩
  rw [weight_read aa,weight_read bb,ab]

theorem checked_realization (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    {k n : Iℕ V} (ms : V.mem s T) (cp : InternalTree.Cell V.toSets p s k.val (n+1).val g P)
    (lo : V.sub m n.val) (below : V.mem k.val l) (fresh : ¬V.mem s B)
    (sp : Space V (arity V.toSets κ N k.val) F)
    (mf : V.Map f T V.omega) (bd : ∀ v, V.mem v T → V.sub (V.app f v) β.val)
    (wx : WordTickets V κ N T f s k.val X)
    (check : Check V.toSets κ N k.val g h) (bp : 0 < β)
    (succ : ∀ v, Child V.toSets κ N T s k.val v → V.sub h (V.app v k.val) →
      BranchSuccess V κ Φ N p B R l m v (V.app f v) β.val side) :
    ∃ c : Iℕ V, c ≤ maskFactor k * (number V F * β) ∧
      BranchSuccess V κ Φ N p B R l m s c.val (maskFactor k * (number V F * β)).val side ∧
      maskFactor k * weightBelow V X h ≤ c + 2*(number V F * β) := by
  obtain ⟨_,cr,pos⟩ := cell_data tree ms cp
  obtain ⟨u,mu,ev⟩ := trim_children std mf h k.val
  have bu (v) (mv : V.mem v T) : V.sub (V.app u v) β.val := by
    by_cases e : V.sub h (V.app v k.val)
    · rw [(ev _ mv).1 e];exact bd _ mv
    rw [(ev _ mv).2 e]
    exact fun _ x => (V.laws.empty_spec _ x).elim
  obtain ⟨Y,wy,ts⟩ := word_tickets std κ pos bu
  have pp : 0 < number V β.val := by rw [number_val];exact bp
  obtain ⟨c,lc,le⟩ := credit_after_check sc (n:=n) cr check sp β.finite pp ts
  have cap := credit_ceil (n:=n+1) sc cr sp β.finite ts lc
  rw [number_val] at le cap
  rw [trimmed_volume wx wy (fun _ x => (ev _ x).1)]
  refine ⟨c,cap,realize_credit std sc tree ms cp lo below fresh sp mu bu wy lc bp cap ?_,le⟩
  intro v ch
  by_cases e : V.sub h (V.app v k.val)
  · rw [(ev _ ch.1).1 e];exact succ _ ch e
  exact .inl ((ev _ ch.1).2 e)

end
end IU11121.Spectra.FreshRows
