import IterationGraph1794

/-! Build the old beth-omega ordinal and its defining sequence in V, using the actual old power sets and the ground well-ordering principle. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {b₀ : ℕ → Obj.{u}}

theorem Ground.run_limit (d : Ground V) (ho : omegaCode ∈ V) (hk : K ∈ V)
    (ord : OrdinalDomain K) (hf : F ∈ V) (fn : SetFunction omegaCode K F)
    (inc : ∀ n, b₀ n ∈ K) (all : ∀ n, pairSet (tick n) (b₀ n) ∈ F)
    (lt : ∀ n, b₀ n ∈ b₀ (n+1)) : ∃ Θ, OldSequence V Θ b₀ := by
  have fm : Formula V (fun x => ∃ i ∈ omegaCode, ∃ y ∈ K, pairSet i y ∈ F ∧ x ∈ y) := by
    ground_formula
  obtain ⟨Θ,ht,m⟩ := d.sep hk _ fm
  have hits (i) (hi : i ∈ omegaCode) (y) (hy : y ∈ K) (e : pairSet i y ∈ F) :
      ∃ n, y.Equiv (b₀ n) := by
    obtain ⟨n,r⟩ := (ticks _).mp hi
    exact ⟨n,(fn.2 _ (tick_in n)).2 _ hy _ (inc n)
      ((PSet.Mem.congr_left (pairSet_congr r (.refl _))).mp e) (all n)⟩
  have ins (n) := (m _).mpr ⟨inc n,_,tick_in (n+1),_,inc _,all _,lt n⟩
  have sub (x) (h : x ∈ Θ) := ((m _).mp h).1
  refine ⟨_,ht,⟨?_,fun _ hx _ hy => ord.linear _ (sub _ hx) _ (sub _ hy)⟩,ins,?_,
    _,hf,⟨?_,fun i hi => ⟨?_,fun _ hx _ hy => (fn.2 i hi).2 _ (sub _ hx) _ (sub _ hy)⟩⟩,all⟩
  · intro y hy x hx
    obtain ⟨yk,_,hi,_,hz,e,t⟩ := (m _).mp hy
    exact (m _).mpr ⟨ord.trans yk hx,_,hi,_,hz,e,(ord.element hz).trans t hx⟩
  · intro x hx
    obtain ⟨_,_,hi,_,hy,e,v⟩ := (m _).mp hx
    obtain ⟨_,t⟩ := hits _ hi _ hy e
    exact ⟨_,(PSet.Mem.congr_right t).mp v⟩
  · intro z hz
    obtain ⟨_,hi,_,hy,e⟩ := fn.1 _ hz
    obtain ⟨_,t⟩ := hits _ hi _ hy ((PSet.Mem.congr_left e).mp hz)
    exact ⟨_,hi,_,(PSet.Mem.congr_left t).mpr (ins _),e⟩
  · obtain ⟨_,hy,e⟩ := (fn.2 i hi).1
    obtain ⟨_,t⟩ := hits _ hi _ hy e
    exact ⟨_,(PSet.Mem.congr_left t).mpr (ins _),e⟩

theorem Ground.beth_code (d : Ground V) (w : WellOrderable V)
    (s : SingularData V K M) (ho : omegaCode ∈ K) : ∃ Θ, BethOmega V M Θ := by
  have ov := d.trans s.ground ho
  obtain ⟨_,hg,u,m⟩ := d.power_step w s
  obtain ⟨b,r⟩ := make_iterates s.short u
  obtain ⟨_,hf,fn,h⟩ := d.run_graph ov s.ground s.ordinal s.short hg u r
  have p (n) := m _ (r.inside n) _ (r.inside _) (r.step n)
  have lt (n) := d.strict_power (d.trans s.ground (r.inside n)) (s.ordinal.element (r.inside n))
    (d.trans s.ground (r.inside _)) (s.ordinal.element (r.inside _)) (p n)
  obtain ⟨_,t⟩ := d.run_limit ov s.ground s.ordinal hf fn r.inside h lt
  exact ⟨_,b,t,r.first,p⟩

end IU1794.Extension.Internal.Ordinary.Total
end
