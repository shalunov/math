import NaturalSteps1794

/-! Each finite initial segment of an iteration occurs as an internal graph. Its last value is determined by the single-valued step graph. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {G N : Obj.{u}}

structure Iterates (K M G : Obj.{u}) (b : ℕ → Obj.{u}) : Prop where
  first : b 0 = M
  inside : ∀ n, b n ∈ K
  step : ∀ n, pairSet (b n) (b (n+1)) ∈ G

theorem make_iterates (hm : M ∈ K) (u : SetFunction K K G) :
    ∃ b, Iterates K M G b := by
  let D := {x : Obj.{u} // x ∈ K}
  have m (x : D) : ∃ y : D, pairSet x.val y.val ∈ G := by
    obtain ⟨_,hy,h⟩ := (u.2 _ x.property).1
    exact ⟨⟨_,hy⟩,h⟩
  choose f h using m
  let b : ℕ → D := Nat.rec ⟨M,hm⟩ (fun _ x => f x)
  exact ⟨fun n => (b n).val,rfl,fun n => (b n).property,fun n => h (b n)⟩

variable {b₀ : ℕ → Obj.{u}}

theorem Iterates.history (b : Iterates K M G b₀) (d : Ground V) (ho : omegaCode ∈ V)
    (hk : K ∈ V) (pr : Cartesian omegaCode K T) (p : FullSubsets V T N) (n : ℕ) :
    ∃ Z ∈ N, History K M G Z (tick n) ∧ pairSet (tick n) (b₀ n) ∈ Z := by
  obtain ⟨Z,hz,m⟩ := d.finite_graph hk (ULift.{u+1} (Fin (n+1)))
    (fun i => pairSet (tick i.down.val) (b₀ i.down.val))
    (fun _ => d.ordered (d.trans ho (tick_in _)) (d.trans hk (b.inside _)))
  have sub : Z ⊆ T := by
    apply PSet.subset_iff.mpr
    intro z h
    obtain ⟨i,e⟩ := (m _).mp h
    exact (pr _).mpr ⟨_,tick_in _,_,b.inside _,e⟩
  have hit (i) (h : i ≤ n) : pairSet (tick i) (b₀ i) ∈ Z :=
    (m _).mpr ⟨⟨⟨i,by omega⟩⟩,.refl _⟩
  refine ⟨_,(p _ hz).mpr sub,⟨?_,b.first ▸ hit 0 (by omega),?_⟩,hit n le_rfl⟩
  · intro _ _ _ _ _ _ a c
    obtain ⟨i,ei⟩ := (m _).mp a
    obtain ⟨j,ej⟩ := (m _).mp c
    obtain ⟨t,r⟩ := groundPair_inj ei
    obtain ⟨v,l⟩ := groundPair_inj ej
    have e := tick_inj (t.symm.trans v)
    rw [e] at r
    exact r.trans l.symm
  · intro i hi
    obtain ⟨m',e⟩ := (ticks _).mp (omega_ord.trans (tick_in _) hi)
    have t := tick_compare ((PSet.Mem.congr_left e).mp hi)
    have s : SuccTest i (tick (m'+1)) := by
      simpa only [SuccTest,PSet.Mem.congr_left e,PSet.Mem.congr_right e,
        show ∀ z : Obj.{u}, z.Equiv i ↔ z.Equiv (tick.{u} m') from
          fun _ => ⟨fun h => h.trans e,fun h => h.trans e.symm⟩] using tick_step.{u} m'
    exact ⟨_,tick_in _,s,_,b.inside m',_,b.inside _,
      (PSet.Mem.congr_left (pairSet_congr e (.refl _))).mpr (hit m' (by omega)),
      hit _ t,b.step m'⟩

end IU1794.Extension.Internal.Ordinary.Total
end
