module
public import SparseCut14
@[expose] public section
noncomputable section
open Set Filter Topology Function Polynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Program
variable {β S A : Type} [CommRing A]

def Germ (f:ℝ→ℝ) (t:ℝ) := AnalyticAt ℝ f t ∧ ∀ᶠ s in 𝓝 t, f s=0 ↔ f t=0
theorem germ_congr {f g:ℝ→ℝ} {t:ℝ} (e:f=ᶠ[𝓝 t] g) : Germ f t ↔ Germ g t := by
  unfold Germ
  rw [analyticAt_congr e,e.eq_of_nhds]
  apply and_congr_right;intro _
  apply Filter.eventually_congr
  filter_upwards [e] with s hs;rw [hs]

def bad (p:Program β) (T:OpenTower S A) (v:β→A) (x:S) (t:ℝ) :=
  ¬Germ (fun u=>p.run (fun j=>T.ev x u (v j))) t

theorem germ_again (p : Program (Option β)) {A B S U : Type} [CommRing A] [CommRing B]
    (T:OpenTower S A) (V:OpenTower U B) (s:Instr β) (ρ:U→S) (v:β→A) (w:β→B) (y:B)
    (old : ∀x t,t∈V.dom x→∀j,V.ev x t (w j)=T.ev (ρ x) t (v j))
    (newv : ∀x t,t∈V.dom x→V.ev x t y=s.eval (fun j=>T.ev (ρ x) t (v j)))
    (h : SparseOn V.dom (p.bad V (Option.elim' y w))) :
    SparseOn V.dom (fun x t=>(step s p).bad T v (ρ x) t) := by
  apply sparse_congr _ h
  intro x t ht
  apply not_congr
  apply germ_congr
  filter_upwards [(V.isOpen x).mem_nhds ht] with a ha
  apply congrArg p.run
  funext j;cases j with
  | none=>exact newv x a ha
  | some j=>exact old x a ha j
theorem sparse_two {I : S→Set ℝ} {p q r : S→ℝ→Prop}
    (hp:SparseOn I p) (hq:SparseOn I q)
    (choose : ∀x,(∀t∈I x,r x t↔p x t) ∨ (∀t∈I x,r x t↔q x t)) : SparseOn I r := by
  obtain ⟨A,hA⟩ := hp;obtain ⟨B,hB⟩ := hq
  refine ⟨A+B,fun x=>?_⟩
  rcases choose x with h|h
  · intro s hs;exact (hA x s (fun t ht=>⟨(hs t ht).1,(h t (hs t ht).1).mp (hs t ht).2⟩)).trans (by omega)
  intro s hs;exact (hB x s (fun t ht=>⟨(hs t ht).1,(h t (hs t ht).1).mp (hs t ht).2⟩)).trans (by omega)

/-- Outside uniformly many exceptional points, the *totalized* scalar program
has a genuinely analytic germ and locally constant zero status. -/
theorem regular (p:Program β) (T:OpenTower S A) (v:β→A) : SparseOn T.dom (p.bad T v) := by
  induction p generalizing A S with
  | read j=>
    obtain ⟨K,hK⟩:=T.uniform (v j)
    refine ⟨K,fun x s hs=>?_⟩
    by_cases nz:∃t∈T.dom x,T.ev x t (v j)≠0
    · apply hK x nz s
      intro t ht;refine ⟨(hs t ht).1,?_⟩
      by_contra hn
      have a:=T.analytic (v j) x t (hs t ht).1
      apply (hs t ht).2
      refine ⟨a,?_⟩
      filter_upwards [a.continuousAt.eventually_ne hn] with y hy
      exact ⟨fun h=>(hy h).elim,fun h=>(hn h).elim⟩
    push Not at nz
    have em : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht=>by
      have m: t∈T.dom x := (hs t ht).1
      apply (hs t ht).2
      refine ⟨T.analytic (v j) x t m,?_⟩
      filter_upwards [(T.isOpen x).mem_nhds m] with y hy
      exact ⟨fun _=>nz t m,fun _=>nz y hy⟩
    simp [em]
  | step s p ih=>
    cases s with
    | num a =>
      apply germ_again p T T (.num a) id v v (a:A) (fun _ _ _ _=>rfl) _ (ih T _)
      intro x t _;simp [Instr.eval]
    | ring o i j =>
      apply germ_again p T T (.ring o i j) id v v (o.apply (v i) (v j)) (fun _ _ _ _=>rfl) _ (ih T _)
      intro x t _;cases o <;> simp [Instr.eval,RingOp.apply]
    | unary e i =>
      let V:=T.extend e (v i)
      apply germ_again p T V (.unary e i) id v (Polynomial.C∘v) X _ _ (ih V _)
      · intro x t ht j;simp [V,OpenTower.extend,OpenTower.extendEv]
      intro x t ht;simp [V,OpenTower.extend,OpenTower.extendEv,OpenTower.Y,OpenTower.v,Instr.eval]
    | inv i =>
      apply T.sparse_cut (v i)
      · let V:=T.zeroTower (v i)
        apply germ_again p T V (.inv i) Subtype.val v v 0 (fun _ _ _ _=>rfl) _ (ih V _)
        intro x t ht; have hz : T.ev x.val t (v i)=0 := x.property t ht
        simp [Instr.eval,hz]
      let U:=T.freeTower (v i)
      have good : ∀x t,t∈U.dom x→U.v (v i) x t≠0 := fun x t ht=>x.nz t ht
      let V:=U.invert (v i) good
      apply germ_again p T V (.inv i) OpenTower.FreeParam.x v (Polynomial.C∘v) X _ _ (ih V _)
      · intro x t ht j;simp [V,U,OpenTower.invert,OpenTower.invEv,OpenTower.freeTower,OpenTower.restrict]
      intro x t ht;simp [V,U,OpenTower.invert,OpenTower.invEv,OpenTower.freeTower,OpenTower.restrict,OpenTower.v,Instr.eval]
    | flag i j =>
      let h:=v j-v i
      apply T.sparse_cut h
      · let V:=T.zeroTower h
        apply germ_again p T V (.flag i j) Subtype.val v v 0 (fun _ _ _ _=>rfl) _ (ih V _)
        intro x t ht
        have z:=x.property t ht
        change T.ev x.val t (v j-v i)=0 at z
        rw [map_sub,sub_eq_zero] at z
        simp [Instr.eval,z]
      let V:=T.freeTower h
      apply sparse_two (ih V (Option.elim' 1 v)) (ih V (Option.elim' 0 v))
      intro x
      have aux (a:A) (eq:∀s∈x.I,V.ev x s a=Instr.eval (.flag i j) (fun k=>T.ev x.x s (v k)))
          (t:ℝ) (ht:t∈x.I) :
          (step (.flag i j) p).bad T v x.x t ↔ p.bad V (Option.elim' a v) x t := by
        apply not_congr
        apply germ_congr
        filter_upwards [x.io.mem_nhds ht] with s hs
        apply congrArg p.run
        funext k;cases k <;> first | exact (eq s hs).symm | rfl
      rcases free_sign T h x with pos|np
      · left;apply aux 1;intro t ht
        have z:=pos t ht
        change 0<T.ev x.x t (v j-v i) at z;rw [map_sub,sub_pos] at z
        simp [Instr.eval,z]
      right;apply aux 0;intro t ht
      have z:=np t ht
      change ¬0<T.ev x.x t (v j-v i) at z;rw [map_sub,sub_pos] at z
      simp [Instr.eval,z]
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Program
end
