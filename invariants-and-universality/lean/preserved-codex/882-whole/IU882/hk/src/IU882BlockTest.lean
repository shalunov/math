import IU882FiniteUse
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Direct
universe u
variable {M : Model.{u}}
open Machine
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {Γ : Type u} {A : Ctx M Γ} {a b : Γ → Real M} {i j k : Γ → N M}

theorem cp_mono {a b c d : N M} (h : a ≤ c) (k : b ≤ d) : cp a b ≤ cp c d :=
  ll (monoL b (monoT (ll (monoL b h) (monoR c k)))) (monoR _ k)

theorem bitSmall (x : Real M) (i : N M) : bit x i ≤ 1 := by
  unfold bit; split
  · exact refl _
  · exact zle _

theorem tabBound (n : N M) : ∃ m, ∀ x : Real M, tab n (bit x) ≤ m := by
  have h : ∃ m, ∀ x : Real M, stack (bit x) n ≤ m := by
    apply D.ind (r:=fun i => ∃ m, ∀ x : Real M, stack (bit x) i ≤ m) _ _ _ n
    · apply D.exN; apply D.allR
      have f := (RV.view (V.last (base M).up)).bit
      have b := (Num.norm (V.root M)).up.up
      apply Num.le _ (Num.norm (V.last _)).up
      apply Num.iter (Num.const _) b
      exact (f.up.up.call (Num.norm (V.last _)).up).cp (Num.norm (V.last _))
    · refine ⟨0,fun x => ?_⟩
      have step : Step (fun i j => cp (bit x i) j) :=
        fun a b => ((RV.const x).bit.call a).cp b
      rw [stack,iter_zero _ step]
      exact refl _
    · rintro i ⟨m,k⟩
      refine ⟨cp 1 m,fun x => ?_⟩
      rw [stack_s (bitIn x)]
      exact cp_mono (bitSmall x i) (k x)
  obtain ⟨m,b⟩ := h
  exact ⟨cp n m, fun x => cp_mono (refl _) (b x)⟩

def Slice (n w : N M) (x : Real M) :=
  ∀ j, n ≤ j → j < lo w → bit x j = bool (look w j)

def Exclude (n i u v : N M) :=
  ∀ x y : Real M, Slice n u x → Slice n v y →
    tab n (bit x) = lo i → ¬ ComputesAt x y (hi i)
def Progress (n k : N M) :=
  ∃ u v, n < lo u ∧ lo u = lo v ∧ ∀ j, j < k → Exclude n j u v

theorem dSlice (h : Num A i) (l : Num A j) (w : RV A a) :
    D A fun t => Slice (i t) (j t) (a t) := by
  have u := Num.norm (V.last A)
  apply D.allN
  exact (h.up.le u).imp ((u.lt l.lo.up).imp ((w.up.bit.call u).eq (l.up.look u).bool))

syntax "block1" : tactic
macro_rules
  | `(tactic| block1) => `(tactic| first
    | with_reducible apply dComputesAt | with_reducible apply dSlice
    | with_reducible apply Num.tab | with_reducible apply RV.bit
    | loc1)
macro "blockD" : tactic => `(tactic| repeat' block1)

theorem dProgress (h : Num A i) (l : Num A j) :
    D A fun t => Progress (i t) (j t) := by
  unfold Progress Exclude
  blockD

theorem progress0 (n : N M) : Progress n 0 := by
  refine ⟨cp (S n) 0,cp (S n) 0,?_,rfl,fun _ t => (lt0 _ t).elim⟩
  rw [lo_cp]; exact next _

theorem prefix_eq {n : N M} {x y : Real M} (e : tab n (bit x) = tab n (bit y)) :
    Agree x y n := by
  intro i h
  rw [← look_tab (bitIn x) h,e,look_tab (bitIn y) h]

theorem progress_step (n i : N M) (h : Progress n i) : Progress n (S i) := by
  obtain ⟨u,v,nu,eq,w⟩ := h
  by_cases ex : ∃ x y : Real M, Slice n u x ∧ Slice n v y ∧
      tab n (bit x) = lo i ∧ ComputesAt x y (hi i)
  · obtain ⟨x,y,hx,_,e,d⟩ := ex
    obtain ⟨m,t⟩ := d.2 (lo v)
    let L := S (plus m (lo v))
    have lv : lo v < L := ltS.mpr (leQ _ _)
    have lm : m ≤ L := le_of_lt (ltS.mpr (leP _ _))
    have lu : lo u < L := eq.symm ▸ lv
    let f := fun j => if j < lo v then look v j else if bit y (lo v) = 0 then 1 else 0
    have hf : Inside f := by apply graph_exists; unfold f bit; fw
    let a := tab L (bit x)
    let b := tab L f
    have la : lo a = L := lo_tab _ _
    have lb : lo b = L := lo_tab _ _
    have left {z : Real M} (hz : Slice n a z) (j) (nj : n ≤ j) (jl : j < L) :
        bit z j = bit x j := by
      have k := hz j nj (by rwa [la])
      rw [show look a j = bit x j from look_tab (bitIn x) jl,bit_bool] at k
      exact k
    have right {z : Real M} (hz : Slice n b z) (j) (nj : n ≤ j) (jl : j < L) :
        bit z j = bool (f j) := by
      have k := hz j nj (by rwa [lb])
      rwa [show look b j = f j from look_tab hf jl] at k
    refine ⟨a,b,by rw [la]; exact trans nu lu,la.trans lb.symm,fun j l => ?_⟩
    rcases ltS.mp l with l|l
    · subst j
      intro z r za rb o cr
      have ag : Agree x z m := by
        intro j h
        rcases split_lt j n with h'|h'
        · exact prefix_eq (e.trans o.symm) j h'
        · exact (left za j h' (tll h lm)).symm
      have k := t z r ag cr.1
      have nv : n ≤ lo v := le_of_lt (by rwa [← eq])
      rw [right rb _ nv lv] at k
      by_cases s : bit y (lo v) = 0
      · simp [f,ir,s,Ne.symm nz] at k
      · simp [f,ir,s] at k
    · intro z r za rb
      apply w j l z r
      · exact fun j nj ju => (left za _ nj (trans ju lu)).trans (hx _ nj ju)
      · intro j nj jv
        rw [right rb _ nj (trans jv lv)]
        simp only [f,ite_eq_left jv]
  · refine ⟨u,v,nu,eq,fun j l => ?_⟩
    rcases ltS.mp l with l|l
    · subst j
      exact fun x y a b e d => ex ⟨x,y,a,b,e,d⟩
    · exact w j l

theorem progress (n k : N M) : Progress n k :=
  D.ind (r:=Progress n) (dProgress (Num.const n) (Num.norm (V.root _)))
    (progress0 n) (progress_step n) k

end IU882.Direct
