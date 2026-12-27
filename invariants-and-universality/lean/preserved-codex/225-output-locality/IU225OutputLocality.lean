import IU863Programs

open IU16410 IU823FO Classical
open IU823FO.Machine
noncomputable section
namespace IU225.OutputLocality
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 4500

/-- Use a model-natural prefix bound, not a standard natural. -/
def Agreement (o v : Fn M) (d : N M) : Prop :=
  ∀ i, i < d → o i = v i

theorem Agreement.mono {o v : Fn M} {a b : N M}
    (h : Agreement o v b) (ab : a ≤ b) : Agreement o v a :=
  fun i hi => h i (tll hi ab)

theorem pair_bound (a b : N M) : ∃ d, a ≤ d ∧ b ≤ d := by
  rcases total a b with h|h
  · exact ⟨b,h,IU823FO.refl _⟩
  · exact ⟨a,IU823FO.refl _,Or.inr h⟩

private theorem pair_map {Γ : Type u} {A : Ctx M Γ} {f g : Γ → M.obj}
    (hf : A.var f) (hg : A.var g) :
    A.Map (base M).up (fun x => (f x,g x)) := by
  rintro q (e|⟨s,e,d⟩)
  · subst q; exact hg
  rcases e with rfl|⟨a,rfl⟩
  · subst q; exact hf
  · subst q; exact A.param a

/-- Internally finite collections of definable monotone requirements have a
common bound. No standard-finite recursion or external choice of a table. -/
theorem uniform_bound {q : N M → N M → Prop}
    (definable : D (base M).up (fun p => q (asN M p.1) (asN M p.2)))
    (grow : ∀ i a b, a ≤ b → q i a → q i b)
    (m : N M) (h : ∀ i, i < m → ∃ a, q i a) :
    ∃ a, ∀ i, i < m → q i a := by
  suffices ∀ m : N M, (∀ i, i < m → ∃ a, q i a) →
      ∃ a, ∀ i, i < m → q i a from this m h
  intro n
  apply D.ind (r := fun n => (∀ i, i < n → ∃ a, q i a) →
      ∃ a, ∀ i, i < n → q i a) _ _ _ n
  · apply D.imp
    · apply D.allN; apply D.imp; · fd
      apply D.exN
      exact definable.pull (pair_map (A := (base M).up.up) (.inr ⟨_,.inl rfl,rfl⟩) (.inl rfl))
    · apply D.exN; apply D.allN; apply D.imp; · fd
      exact definable.pull (pair_map (A := (base M).up.up) (.inl rfl) (.inr ⟨_,.inl rfl,rfl⟩))
  · exact fun _ => ⟨0,fun i hi => (lt0 i hi).elim⟩
  · intro k ih hk
    obtain ⟨a,ha⟩ := ih (fun i hi => hk i (ltS.mpr (Or.inr hi)))
    obtain ⟨b,hb⟩ := hk k (next k)
    obtain ⟨d,ad,bd⟩ := pair_bound a b
    refine ⟨d,fun i hi => ?_⟩
    rcases ltS.mp hi with rfl|hi
    · exact grow _ _ _ bd hb
    · exact grow _ _ _ ad (ha _ hi)

/-- A checked output of the original execution is stable in *every* total
realization of the same opcode table whose oracle agrees below the bound. -/
def AtBound (o P F : M.obj) (n k i d : N M) : Prop :=
  ∀ q G, Agreement (val M o) (val M q) d →
    Execution (val M q) n P G → entry M F k i = entry M G k i

theorem AtBound.mono {o P F : M.obj} {n k i a b : N M}
    (h : AtBound o P F n k i a) (ab : a ≤ b) : AtBound o P F n k i b :=
  fun q G e => h q G (e.mono ab)

private theorem executionD {Γ : Type u} {A : Ctx M Γ}
    {q p f : Γ → M.obj} {n : Γ → N M}
    (hq : V A q) (hp : V A p) (hf : V A f) (hn : Num A n) :
    D A (fun a => Execution (val M (q a)) (n a) (p a) (f a)) := by
  unfold Execution
  apply D.allN; apply D.imp; · fd
  apply D.and
  · unfold entry; fg
  · unfold Row entry; fx

theorem atBoundD {Γ : Type u} {A : Ctx M Γ}
    {o p f : Γ → M.obj} {n k i d : Γ → N M}
    (ho : V A o) (hp : V A p) (hf : V A f) (hn : Num A n)
    (hk : Num A k) (hi : Num A i) (hd : Num A d) :
    D A (fun a => AtBound (o a) (p a) (f a) (n a) (k a) (i a) (d a)) := by
  unfold AtBound
  apply D.all; apply D.all; apply D.imp
  · unfold Agreement; fd
  apply D.imp
  · exact executionD (V.last A).up hp.up.up (V.last _) hn.up.up
  · unfold entry; fd

private theorem cpeq {a b c d : N M} :
    cp a b = cp c d ↔ a = c ∧ b = d :=
  ⟨cp_inj,by rintro ⟨rfl,rfl⟩; rfl⟩
private theorem seqv {a b : N M} : S a = S b ↔ a = b :=
  ⟨injS,congrArg S⟩
private theorem zs (a : N M) : (0 : N M) ≠ S a := Ne.symm (sn a)
private theorem one : (1 : N M) = S 0 := rfl

private theorem localRow {o P F : M.obj} {n k r : N M} {t : Fn M}
    (h : Row (val M o) F k r t)
    (prior : ∀ j, j < k → ∀ i, ∃ d, AtBound o P F n j i d)
    (i : N M) :
    ∃ d, ∀ q G, Agreement (val M o) (val M q) d →
      Execution (val M q) n P G →
      ∀ u : Fn M, Row (val M q) G k r u → t i = u i := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨a,rfl,rfl⟩|
    ⟨j,hj,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,w⟩⟩|
    ⟨j,l,hj,hl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|
    ⟨j,l,m,hj,hl,hm,rfl,rfl⟩
  · refine ⟨S i,fun q G eq _ u z => ?_⟩
    simp only [Row,cpeq,one,zs,and_false,true_and,false_and,or_false,
      exists_false] at z
    rw [z]
    exact eq i (next i)
  · refine ⟨0,fun q G _ _ u z => ?_⟩
    simp only [Row,cpeq,one,seqv,zs,sn,and_false,true_and,false_and,or_false,false_or,
      exists_false] at z
    rw [z]
  · refine ⟨0,fun q G _ _ u z => ?_⟩
    simp only [Row,cpeq,one,seqv,zs,sn,and_false,true_and,false_and,or_false,false_or,
      exists_false] at z
    obtain ⟨_,rfl,e⟩ := z
    rw [e]
  · obtain ⟨d,hd⟩ := prior j hj i
    refine ⟨d,fun q G eq ex u z => ?_⟩
    simp only [Row,cpeq,one,seqv,zs,sn,and_false,true_and,false_and,or_false,false_or,
      exists_false] at z
    obtain ⟨_,_,rfl,e⟩ := z
    rw [e]
    dsimp only
    rw [hd q G eq ex]
  · obtain ⟨d,hd⟩ := prior j hj i
    refine ⟨d,fun q G eq ex u z => ?_⟩
    simp only [Row,cpeq,one,seqv,zs,sn,and_false,true_and,false_and,or_false,false_or,
      exists_false] at z
    obtain ⟨_,_,rfl,e⟩ := z
    rw [e]
    dsimp only
    rw [hd q G eq ex]
  · obtain ⟨d,hd⟩ := prior j hj i
    refine ⟨d,fun q G eq ex u z => ?_⟩
    simp only [Row,cpeq,one,seqv,zs,sn,and_false,true_and,false_and,or_false,false_or,
      exists_false] at z
    obtain ⟨_,_,rfl,e⟩ := z
    rw [e]
    dsimp only
    rw [hd q G eq ex]
  · obtain ⟨d,hd⟩ := uniform_bound
      (q := fun a d => AtBound o P F n j (cp i a) d)
      (by apply atBoundD <;> fd)
      (fun _ _ _ e h => h.mono e) (S (t i))
      (fun a _ => prior j hj (cp i a))
    refine ⟨d,fun q G eq ex u z => ?_⟩
    simp only [Row,cpeq,one,seqv,zs,sn,and_false,true_and,false_and,or_false,false_or,
      exists_false] at z
    obtain ⟨_,_,rfl,e⟩ := z
    apply Smallest.eq (P := fun a => entry M G j (cp i a) = 0) _ (e i)
    refine ⟨?_,fun a ha ez => (w i).2 _ ha ?_⟩
    · change entry M G j (cp i (t i)) = 0
      rw [← hd (t i) (next _) q G eq ex]
      exact (w i).1
    · rw [hd a (ltS.mpr (Or.inr ha)) q G eq ex]
      exact ez
  · obtain ⟨a,ha⟩ := prior l hl i
    obtain ⟨b,hb⟩ := prior j hj (entry M F l i)
    obtain ⟨d,ad,bd⟩ := pair_bound a b
    refine ⟨d,fun q G eq ex u z => ?_⟩
    simp only [Row,cpeq,one,seqv,zs,sn,and_false,true_and,false_and,or_false,false_or,
      exists_false] at z
    obtain ⟨_,_,_,_,⟨rfl,rfl⟩,e⟩ := z
    rw [e]
    dsimp only
    rw [← ha q G (eq.mono ad) ex]
    exact hb q G (eq.mono bd) ex
  · obtain ⟨a,ha⟩ := prior j hj i
    obtain ⟨b,hb⟩ := prior l hl i
    obtain ⟨d,ad,bd⟩ := pair_bound a b
    refine ⟨d,fun q G eq ex u z => ?_⟩
    simp only [Row,cpeq,one,seqv,zs,sn,and_false,true_and,false_and,or_false,false_or,
      exists_false] at z
    obtain ⟨_,_,_,_,⟨rfl,rfl⟩,e⟩ := z
    rw [e]
    dsimp only
    rw [ha q G (eq.mono ad) ex,hb q G (eq.mono bd) ex]
  · let stepF : N M → N M → N M :=
      fun a b => entry M F l (cp (lo i) (cp a b))
    have stepF_def : Step stepF := by
      intro Γ A a b ha hb
      unfold stepF entry
      fd
    obtain ⟨T,hT⟩ := trace_exists (entry M F j (lo i)) stepF_def (hi i)
    obtain ⟨a,ha⟩ := prior j hj (lo i)
    obtain ⟨b,hb⟩ := uniform_bound
      (q := fun s d => AtBound o P F n l (cp (lo i) (cp s (val M T s))) d)
      (by apply atBoundD <;> fd)
      (fun _ _ _ e h => h.mono e) (hi i)
      (fun s _ => prior l hl (cp (lo i) (cp s (val M T s))))
    obtain ⟨d,ad,bd⟩ := pair_bound a b
    refine ⟨d,fun q G eq ex u z => ?_⟩
    simp only [Row,cpeq,one,seqv,zs,sn,and_false,true_and,false_and,or_false,false_or,
      exists_false] at z
    obtain ⟨_,_,_,_,⟨rfl,rfl⟩,e⟩ := z
    have hG : Trace (entry M G j (lo i))
        (fun s v => entry M G l (cp (lo i) (cp s v))) (hi i) T := by
      refine ⟨hT.1.trans (ha q G (eq.mono ad) ex),fun s hs => ?_⟩
      exact (hT.2 s hs).trans (hb s hs q G (eq.mono bd) ex)
    rw [e]
    exact hT.unique.trans hG.unique.symm
  · obtain ⟨a,ha⟩ := prior j hj i
    obtain ⟨b,hb⟩ := prior l hl i
    obtain ⟨c,hc⟩ := prior m hm i
    obtain ⟨x,ax,bx⟩ := pair_bound a b
    obtain ⟨d,xd,cd⟩ := pair_bound x c
    refine ⟨d,fun q G eq ex u z => ?_⟩
    simp only [Row,cpeq,one,seqv,sn,and_false,true_and,false_and,or_false,false_or,
      exists_false] at z
    obtain ⟨_,_,_,_,_,_,⟨rfl,rfl,rfl⟩,e⟩ := z
    rw [e]
    dsimp only
    rw [ha q G (eq.mono (ll ax xd)) ex,hb q G (eq.mono (ll bx xd)) ex,
      hc q G (eq.mono cd) ex]

/-- A given total execution certifies a finite query cutoff for every
selected register and input, including least search and primitive recursion. -/
theorem execution_local {o P F : M.obj} {n k : N M}
    (h : Execution (val M o) n P F) (hk : k < n) (i : N M) :
    ∃ d, AtBound o P F n k i d := by
  suffices ∀ b : N M, ∀ j, j < b → j < n → ∀ i, ∃ d, AtBound o P F n j i d
    from this n k hk hk i
  intro b
  apply D.ind (r := fun b => ∀ j, j < b → j < n →
    ∀ i, ∃ d, AtBound o P F n j i d) _ _ _ b
  · repeat' first | with_reducible apply atBoundD | fo4
  · exact fun j hj => (lt0 j hj).elim
  · intro s ih j hj hn i
    rcases ltS.mp hj with rfl|hj
    · obtain ⟨d,e⟩ := localRow (h j hn).2
        (fun l hl t => ih l hl (IU823FO.trans hl hn) t) i
      exact ⟨d,fun q G eq ex => e q G eq ex _ (ex j hn).2⟩
    · exact ih j hj hn i

/-- Same numeral, same packed opcodes, same output wherever the other
oracle has a total result and matches this internally finite prefix. -/
theorem fixed_code_output_local {o : Fn M} (ho : Inside o) {c i y : N M}
    (h : IU863.Result o c i y) :
    ∃ d, ∀ (v : Fn M), Inside v → Agreement o v d →
      ∀ z, IU863.Result v c i z → z = y := by
  obtain ⟨o,rfl⟩ := ho.repr
  obtain ⟨n,k,P,F,rfl,hk,_,h,rfl⟩ := h
  obtain ⟨d,hd⟩ := execution_local h hk i
  refine ⟨d,fun v hv eq z hz => ?_⟩
  obtain ⟨q,rfl⟩ := hv.repr
  obtain ⟨m,l,Q,G,e,_,_,g,rfl⟩ := hz
  obtain ⟨rfl,e⟩ := cp_inj e
  obtain ⟨rfl,e⟩ := cp_inj e
  have gP : Execution (val M q) n P G := by
    intro a ha
    refine ⟨(g a ha).1,?_⟩
    rw [IU863.pack_eq (cp_inj e).2 a ha]
    exact (g a ha).2
  exact (hd q G eq gP).symm

end IU225.OutputLocality
