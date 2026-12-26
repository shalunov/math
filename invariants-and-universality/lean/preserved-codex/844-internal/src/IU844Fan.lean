import IU844Geometric
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c n j t s z o U x y : M}
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

def Mixed (w c U n t : M) : Prop :=
  ∀ m, m ∈ᵐ w → ∃ x y, x ∈ᵐ c ∧ y ∈ᵐ c ∧ x ∈ᵐ U ∧ ¬ y ∈ᵐ U ∧
    PrefixEq x y m ∧ PrefixEq t x n

def MixedNext (w c U n t k : M) : Prop :=
  ∀ m, m ∈ᵐ w → ∃ x y, x ∈ᵐ c ∧ y ∈ᵐ c ∧ x ∈ᵐ U ∧ ¬ y ∈ᵐ U ∧
    PrefixEq x y m ∧ PrefixEq t x n ∧ App x n k

def UniformAt (c U n : M) : Prop :=
  ∀ x y, x ∈ᵐ c → y ∈ᵐ c → PrefixEq x y n → x ∈ᵐ U → y ∈ᵐ U

theorem Mixed.next (h : Mixed w c U n s) (zf : ZF M) (hw : Omega w)
    (hc : Cantor w c) (hn : n ∈ᵐ w) :
    ∃ k, k ∈ᵐ w ∧ MixedNext w c U n s k := by
  obtain ⟨b,⟨z,o,ez,so,sb⟩,cb⟩ := hc
  have zw := zf.zmem hw ez
  have ow := zf.smem hw zw so
  by_contra no
  have nz : ¬ MixedNext w c U n s z := fun k => no ⟨z,zw,k⟩
  have no' : ¬ MixedNext w c U n s o := fun k => no ⟨o,ow,k⟩
  unfold MixedNext at nz no'
  obtain ⟨i,ni⟩ := not_forall.mp nz
  obtain ⟨hi,ni⟩ := not_imp.mp ni
  obtain ⟨j,nj⟩ := not_forall.mp no'
  obtain ⟨hj,nj⟩ := not_imp.mp nj
  have big : ∃ m, m ∈ᵐ w ∧ Sub i m ∧ Sub j m := by
    rcases zf.comparable hw hi hj with le|le
    · exact ⟨j,hj,le,.refl _⟩
    · exact ⟨i,hi,.refl _,le⟩
  obtain ⟨m,hm,im,jm⟩ := big
  obtain ⟨a,d,ac,dc,au,du,e,f⟩ := h m hm
  obtain ⟨k,hk⟩ := ((cb a).1 ac).1.total hn
  have kb := ((cb a).1 ac).2 _ _ hn hk
  rcases (sb k).1 kb with ko|rfl
  · have kz := ((so k).1 ko).elim (fun e => absurd e (ez _)) id
    exact ni ⟨a,d,ac,dc,au,du,e.shorten im,f,kz ▸ hk⟩
  · exact nj ⟨a,d,ac,dc,au,du,e.shorten jm,f,hk⟩

theorem FO.mixed (w c U : M) : Internal₂ (Mixed w c U) := by
  intro α x y hx hy
  unfold Mixed
  repeat' first | apply FO.pref | in_step

theorem FO.mixedNext (w c U : M) : Internal₃ (MixedNext w c U) := by
  intro α x y z hx hy hz
  unfold MixedNext
  repeat' first | apply FO.pref | in_step

theorem ZF.selectRun (zf : ZF M) (hw : Omega w) {R : M → M → M → Prop}
    (d : Internal₃ R) :
    ∃ p, Maps p w w ∧ ∀ i s k, i ∈ᵐ w → Maps s i w → PrefixEq s p i → App p i k →
      (∃ l, l ∈ᵐ w ∧ R i s l) → R i s k := by
  obtain ⟨z,_,hz⟩ := hw.1.1
  have dr : Internal₃ (MinOrZero w z R) := by
    intro α i s k hi hs hk
    unfold MinOrZero Sub
    repeat' first | apply d | in_step
  have rr : Rule w (MinOrZero w z R) :=
    fun i s _ _ => minTotal zf hw hz d i s
  obtain ⟨p,r⟩ := rr.play zf hw dr
  exact ⟨p,r.1,fun i s k hi ms eq app ex =>
    (r.2 i s k hi ms eq app).elim And.left (fun e => absurd ex e.2)⟩

/-- Uniform clopen length by an internal branch through arbitrarily long
mixed cylinders. The induction and the branch both live on w. -/
theorem Clopen.uniform (cl : Clopen w c U) (zf : ZF M) (hw : Omega w)
    (hc : Cantor w c) : ∃ n, n ∈ᵐ w ∧ UniformAt c U n := by
  by_contra no
  obtain ⟨p,mp,next⟩ := zf.selectRun hw (FO.mixedNext w c U)
  have mixed : ∀ n, n ∈ᵐ w → Mixed w c U n p := by
    refine zf.inductionOn hw (fun i => Mixed w c U i p)
      (FO.mixed w c U (FO.proj _) (FO.const p)) ?_ ?_
    · intro z ez m hm
      by_contra bad
      apply no
      refine ⟨m,hm,?_⟩
      intro a b ac bc eq au
      by_contra bu
      exact bad ⟨a,b,ac,bc,au,bu,eq,fun k hk => absurd hk (ez k)⟩
    · intro i j hi sj ih
      obtain ⟨s,ms,e⟩ := zf.initial mp (zf.natSub hw hi)
      obtain ⟨k,hk⟩ := mp.1.total hi
      have sm : Mixed w c U i s := by
        intro m hm
        obtain ⟨a,b,ac,bc,au,bu,eq,ep⟩ := ih m hm
        exact ⟨a,b,ac,bc,au,bu,eq,e.trans ep⟩
      have step := next i s k hi ms e hk (sm.next zf hw hc hi)
      intro m hm
      obtain ⟨a,b,ac,bc,au,bu,eq,ea,ak⟩ := step m hm
      refine ⟨a,b,ac,bc,au,bu,eq,?_⟩
      intro l hl v
      rcases (sj l).1 hl with r|rfl
      · exact (e.symm.trans ea) l r v
      · exact ⟨fun h => mp.1.unique hk h ▸ ak,fun h => (hc.graph ac).unique ak h ▸ hk⟩
  have pc : p ∈ᵐ c := by
    obtain ⟨b,_,hb⟩ := hc
    apply (hb p).2
    refine ⟨mp.1,?_⟩
    intro i a hi ha
    obtain ⟨m,s,hm⟩ := hw.1.2 i hi
    obtain ⟨t,_,tc,_,_,_,_,et⟩ := mixed m hm m hm
    exact ((hb t).1 tc).2 i a hi ((et i s.mem a).1 ha)
  by_cases pu : p ∈ᵐ U
  · obtain ⟨i,hi,op⟩ := cl.1.2 p pu
    obtain ⟨a,b,_,bc,_,bu,eq,ea⟩ := mixed i hi i hi
    exact bu (op b bc (ea.trans eq))
  · obtain ⟨G,d,og⟩ := cl.2
    obtain ⟨i,hi,op⟩ := og.2 p ((d p).2 ⟨pc,pu⟩)
    obtain ⟨a,b,ac,_,au,_,_,ea⟩ := mixed i hi i hi
    exact ((d a).1 (op a ac ea)).2 au

end IU844
