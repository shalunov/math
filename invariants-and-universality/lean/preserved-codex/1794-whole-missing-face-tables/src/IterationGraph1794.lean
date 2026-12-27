import FiniteHistory1794

/-! Bounded separation collects the entire natural iteration in V. Only finite histories inside V are used. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {G N : Obj.{u}} {b₀ : ℕ → Obj.{u}}

theorem Iterates.determined (b : Iterates K M G b₀) (u : SetFunction K K G)
    (n : ℕ) (h : History K M G Z (tick n)) : pairSet (tick n) (b₀ n) ∈ Z := by
  induction n with
  | zero => rw [b.first];exact h.2.1
  | succ n ih =>
    have last := ih ⟨h.1,h.2.1,fun _ hi => h.2.2 _ ((ordinal_domain _).trans (tick_step n).1 hi)⟩
    obtain ⟨_,hj,r,_,hx,_,hy,l,m,s⟩ := h.2.2 _ (tick_step n).1
    have e := h.1 _ (tick_in n) _ hx _ (b.inside n) l last
    have v := (u.2 _ (b.inside n)).2 _ hy _ (b.inside (n+1))
      ((PSet.Mem.congr_left (pairSet_congr e (.refl _))).mp s) (b.step n)
    exact (PSet.Mem.congr_left (pairSet_congr (r.at_tick hj) v)).mp m

def FinalEntry (K M G N n x : Obj.{u}) := ∃ Z ∈ N, History K M G Z n ∧ pairSet n x ∈ Z

set_option maxHeartbeats 1100000 in
theorem Ground.run_graph (d : Ground V) (ho : omegaCode ∈ V) (hk : K ∈ V)
    (ord : OrdinalDomain K) (hm : M ∈ K) (hg : G ∈ V) (u : SetFunction K K G) (b : Iterates K M G b₀) :
    ∃ F ∈ V, SetFunction omegaCode K F ∧ ∀ n, pairSet (tick n) (b₀ n) ∈ F := by
  obtain ⟨_,ht,r⟩ := d.product ho hk
  obtain ⟨N,hn,p⟩ := d.power ht
  have mv := d.trans hk hm
  have zv := d.trans ho (tick_in 0)
  have fm : Binary V (FinalEntry K M G N) := by
    unfold Binary FinalEntry History SingleOn SuccTest
    ground_formula
  have ex : Compatible (FinalEntry K M G N) := by
    intro x y z a e t m
    simpa only [FinalEntry,History,PSet.Mem.congr_right e,
      PSet.Mem.congr_left (pairSet_congr e t)] using m
  obtain ⟨F,hf,_,m⟩ := d.relation ho hk _ fm ex
  have all (x) (hx : x ∈ omegaCode) : ∃ y ∈ K, pairSet x y ∈ F := by
    obtain ⟨n,e⟩ := (ticks _).mp hx
    exact ⟨_,b.inside n,(PSet.Mem.congr_left (pairSet_congr e (.refl _))).mpr
      ((m _ (tick_in n) _ (b.inside n)).mpr (b.history d ho hk r p n))⟩
  obtain ⟨_,ht',v,s⟩ := d.first_values ho hk ord hf all
  refine ⟨_,ht',v,fun n => ?_⟩
  obtain ⟨_,hy,w⟩ := (v.2 _ (tick_in n)).1
  obtain ⟨_,_,h,t⟩ := (m _ (tick_in n) _ hy).mp (s _ w)
  have e := h.1 _ (tick_in n) _ hy _ (b.inside n) t (b.determined u n h)
  exact (PSet.Mem.congr_left (pairSet_congr (.refl _) e)).mp w

end IU1794.Extension.Internal.Ordinary.Total
end
