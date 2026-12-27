import YuFirstLayer

/-! Stopping records for consecutive first exits. The j-th cell packs
the absolute start and the length of the j-th minimal forbidden prefix.
One additional cell records the final start. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}

namespace Exit
variable {U r s : Real M} {b n m u v : N M}

def tail (r : Real M) (m : N M) := tape (fun i => bit r (plus m i))
theorem tailD (a : RV A x) (t : Num A i) :
    RV A (fun z => tail (x z) (i z)) :=
  FnV.tape (t:=fun z j => bit (x z) (plus (i z) j))
    (bitD a.up (t.up.add (Num.norm (V.last _))))

theorem tail_bit (r : Real M) (m j : N M) : bit (tail r m) j = bit r (plus m j) := by
  have p : Inside (fun i => bit r (plus m i)) :=
    graph_exists (bitD (RV.const r) ((Num.const m).add (Num.norm (V.root _))))
  exact (p.bit_tape j).trans (bit_bool r _)

theorem tail_agree (h : Agree r s (plus u v)) : Agree (tail r u) (tail s u) v :=
  fun _ e => (tail_bit r _ _).trans ((h _ (strictR _ e)).trans (tail_bit s _ _).symm)

def Bad (U r : Real M) (n : N M) := Mark U 0 (Cyl r n)
def Fails (U r : Real M) (n : N M) := Bad U r n ∧ ∀ i, i < n → ¬Bad U r i
def ClosedBody (U r : Real M) := ∀ n, ¬ Bad U r n

theorem badD (U : Real M) (a : RV A x) (t : Num A i) :
    D A (fun z => Bad U (x z) (i z)) := markD (RV.const _) (Num.const _) (cylD a t)
theorem failsD (U : Real M) (a : RV A x) (t : Num A i) :
    D A (fun z => Fails U (x z) (i z)) := by
  apply D.and (badD _ a t)
  apply D.allN
  let l := Num.norm (V.last A)
  exact (l.lt t.up).imp (badD _ a.up l).neg

theorem failsLocal (a : Agree r s n) (h : Fails U r n) : Fails U s n := by
  unfold Fails Bad at *
  exact ⟨by rw [← cyl_eq a]; exact h.1,fun i t => by rw [← cyl_eq (a.mono (.inr t))]; exact h.2 _ t⟩

theorem fails_unique (h : Fails U r n) (g : Fails U r m) : n = m :=
  anti ((total n m).resolve_right fun e => h.2 m e g.1)
    ((total m n).resolve_right fun e => g.2 n e h.1)

def start (b i : N M) := lo (look b i)
def width (b i : N M) := hi (look b i)
def Pass (U r : Real M) (b i : N M) :=
  start b (S i) = plus (start b i) (width b i) ∧
    Fails U (tail r (start b i)) (width b i)
def Trail (U r : Real M) (b k : N M) :=
  start b 0 = 0 ∧ ∀ i, i < k → Pass U r b i
def Ends (U : Real M) (k m : N M) (r : Real M) :=
  ∃ b, Trail U r b k ∧ start b k = m
def Hits (U : Real M) (k n : N M) (r : Real M) :=
  ∃ m, m ≤ n ∧ Ends U k m r

theorem trailD (U : Real M) (a : RV A x) (p : Num A i) (t : Num A j) :
    D A (fun z => Trail U (x z) (i z) (j z)) := by
  apply D.and ((p.look (Num.const _)).lo.eq (Num.const _))
  apply D.allN
  let l := Num.norm (V.last A)
  let c := p.up.look l
  exact (l.lt t.up).imp (((p.up.look l.s).lo.eq (c.lo.add c.hi)).and
    (failsD _ (tailD a.up c.lo) c.hi))

theorem endsD (U : Real M) (p : Num A i) (t : Num A j) (a : RV A x) :
    D A (fun z => Ends U (i z) (j z) (x z)) := by
  apply D.exN
  let b := Num.norm (V.last A)
  exact (trailD _ a.up b p.up).and ((b.look p.up).lo.eq t.up)

theorem hitsD (U : Real M) (p : Num A i) (t : Num A j) (a : RV A x) :
    D A (fun z => Hits U (i z) (j z) (x z)) := by
  apply D.exN
  let b := Num.norm (V.last A)
  exact (b.le t.up).and (endsD _ p.up b a.up)

theorem hitsR (U : Real M) (m n : N M) : Region M (Hits U m n) :=
  fun a => hitsD U (Num.const _) (Num.const _) a

theorem first_end (U r : Real M) : Ends U 0 0 r := by
  let b := tab (S 0) (fun _ => (0 : N M))
  refine ⟨b,⟨?_,fun i h => (lt0 i h).elim⟩,?_⟩ <;>
    unfold b <;> rw [start,look_tab (inside_const _) (next 0),lo_zero]

theorem previous (h : Ends U (S n) m r) :
    ∃ i t, Ends U n i r ∧ Fails U (tail r i) t ∧ m = plus i t := by
  obtain ⟨b,⟨z,f⟩,rfl⟩ := h
  obtain ⟨e,q⟩ := f n (next n)
  exact ⟨_,_,⟨b,⟨z,fun i l => f _ (trans l (next _))⟩,rfl⟩,q,e⟩

theorem append (h : Ends U n u r) (d : Fails U (tail r u) v) :
    Ends U (S n) (plus u v) r := by
  obtain ⟨b,⟨z,f⟩,rfl⟩ := h
  let g := fun i => if i < n then look b i else
    if i = n then cp (start b n) v else cp (plus (start b n) v) 0
  have gi : Inside g := by apply graph_exists; unfold g start; fw
  let t := tab (S (S n)) g
  have last : start t (S n) = plus (start b n) v := by
    unfold t; rw [start,look_tab gi (next (S n))]
    simp only [g,ite_eq_right (nlt (le_of_lt (next n))),ite_eq_right (ne_of_lt (next n)).symm,lo_cp]
  have pre (i) (l : i ≤ n) : start t i = start b i := by
    unfold t; rw [start,look_tab gi (trans (ltS.mpr l) (next _))]
    rcases l with rfl|p
    · simp [g,ir]
    exact congrArg lo (ite_eq_left p)
  refine ⟨t,⟨(pre 0 (zle n)).trans z,fun i l => ?_⟩,last⟩
  unfold Pass
  rw [pre i (ltS.mp l),width,show t = tab (S (S n)) g from rfl,look_tab gi (trans l (next _))]
  rcases ltS.mp l with rfl|p
  · simp only [g,ite_eq_right (ir _),ite_true,hi_cp]
    exact ⟨last,d⟩
  rw [show g i = look b i from ite_eq_left p,pre _ (Sle.mpr p)]
  exact f i p

theorem unique (h : Ends U n u r) (p : Ends U n v r) : u = v := by
  apply D.ind (r:=fun k => ∀ i j, Ends U k i r → Ends U k j r → i = j) _ _ _ n u v h p
  · let a := Num.norm (V.root M)
    apply D.allN; apply D.allN
    let i := (Num.norm (V.last (base M))).up
    let j := Num.norm (V.last (base M).up)
    exact (endsD U a.up.up i (RV.const r)).imp
      ((endsD U a.up.up j (RV.const r)).imp (i.eq j))
  · rintro i j ⟨b,t,rfl⟩ ⟨c,q,rfl⟩
    exact t.1.trans q.1.symm
  intro k ih i j s t
  obtain ⟨a,b,g,d,rfl⟩ := previous s
  obtain ⟨c,e,f,u,rfl⟩ := previous t
  have eq := ih a c g f
  subst c
  rw [fails_unique d u]

theorem localization (U : Real M) (k m : N M) : Local m (Ends U k m) := by
  intro r s a h
  apply D.ind (r:=fun i => ∀ n, Agree r s n → Ends U i n r → Ends U i n s) _ _ _ k m a h
  · let i := (Num.norm (V.root M)).up
    let n := Num.norm (V.last (base M))
    apply D.allN
    exact (agreeD (RV.const r) (RV.const s) n).imp
      ((endsD U i n (RV.const r)).imp (endsD U i n (RV.const s)))
  · intro n _ p
    rw [unique p (first_end U r)]
    exact first_end _ _
  intro i ih n g t
  obtain ⟨j,l,e,b,rfl⟩ := previous t
  exact append (ih j (g.mono (leP _ _)) e) (failsLocal (tail_agree g) b)

theorem hitsL (U : Real M) (k n : N M) : Local n (Hits U k n) :=
  fun a b h ⟨m,l,e⟩ => ⟨m,l,localization _ _ _ a b (h.mono l) e⟩

theorem misses (h : ∀ n, ¬ClosedBody U (tail r n)) (k : N M) :
    ∃ m, Ends U k m r := by
  apply D.ind (r:=fun i => ∃ m, Ends U i m r) _ ⟨_,first_end _ _⟩ _ k
  · apply D.exN
    exact endsD U (Num.norm (V.root M)).up (Num.norm (V.last _)) (RV.const _)
  rintro i ⟨m,d⟩
  obtain ⟨n,e⟩ := Machine.least (P:=Bad U (tail r m))
    (badD U (RV.const _) (Num.norm (V.root _))) (Classical.not_forall.mp (h m) |>.imp
      fun _ t => not_not.mp t)
  exact ⟨_,append d (v:=n) e⟩

end Exit
end IU8114
