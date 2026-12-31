import MartinLR.Wang.Equivalence
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Wang
open MartinLR.Hyp RR.Internal
open IU8114.Finite
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

variable {o a z : Real M} {p q c d l h : Fn M} {u₁ u₂ : N M}
variable {B C L : Γ → N M} {Z : Γ → Real M}
open Computes

def image (p : Fn M) (y : Real M) := tape (fun i => bit y (p i))
def Covers (p : Fn M) (m n : N M) := m ≤ n ∧ ∀ i, i < m → p i < n

theorem imageD (u : Inside p) (y : RV A Y) : RV A (fun z => image p (Y z)) :=
  FnV.tape (bitD y.up ((FnV.fixed u).call (Num.norm (V.last A))))

theorem image_bit (u : Inside p) (y : Real M) (i : N M) :
    bit (image p y) i = bit y (p i) := by
  have a : Inside (fun k => bit y (p k)) := compose (bitIn y) u
  rw [image,a.bit_tape,bit_bool]

theorem imagePC (u : Computes s p) (y : Computes s (bit a)) :
    Computes s (bit (image p a)) :=
  (y.ap u).cong fun _ => (image_bit u.1 _ _).symm

theorem covers (u : Inside p) (m : N M) : ∃ n, Covers p m n := by
  obtain ⟨k,v⟩ := finite_bound u m
  exact ⟨plus m (S k),leP _ _,fun i h => tll (ltS.mpr (v i h)) (leQ _ _)⟩

theorem coversPC (d : Computes s p) (a : Computes s q) (b : Computes s c) :
    Check s (fun z => Covers p (q z) (c z)) :=
  (Check.le a b).both (checkEvery (T:=fun i j => p j < c i)
    (Check.lt (d.ap ident.right) (b.ap ident.left)) a)

theorem image_local (u : Inside p) (e : Covers p m n) (h : Agree a b n) :
    Agree (image p a) (image p b) m := by
  intro i l
  rw [image_bit u,image_bit u]
  exact h _ (e.2 i l)

theorem wordPC (d : Computes s p) (a : Computes s q) (b : Computes s c) :
    Computes s (fun i => Cyl (image p (sample (q i))) (c i)) := by
  apply Computes.tab (r:=fun i => bit (image p (sample (q i)))) b
  exact (samplePC (a.ap ident.left) (d.ap ident.right)).cong fun _ => (image_bit d.1 _ _).symm

theorem effective_pull {P : Real M → Prop} (u : Computes (bit x) p) (v : Marks.Effective x P) :
    Marks.Effective x (fun y => P (image p y)) := by
  obtain ⟨f,c,e⟩ := v
  let B := fun w m => Covers p m (lo w) ∧ f (Cyl (image p (sample w)) m) = 0
  have h := checkSome (T:=B) ((coversPC u ident.right ident.left.left).both
    (Check.eq (c.ap (wordPC u ident.left ident.right)) (kon 0))) ident.left.succ
  refine ⟨_,h,fun y => ?_⟩
  dsimp only
  rw [e]
  constructor
  · intro t n g
    obtain ⟨m,_,⟨l,b⟩,v⟩ := zero_test.mp g
    have q : Covers p m n := by
      rw [Cyl,lo_tab] at l b
      exact ⟨l,b⟩
    apply t m
    rw [cyl_eq (image_local u.1 q (agreeCyl (sample_mem (Cyl y n))))]
    exact v
  intro t m l
  obtain ⟨n,q⟩ := covers u.1 m
  apply t n;apply zero_test.mpr
  refine ⟨m,by rw [Cyl,lo_tab];exact ltS.mpr q.1,by rw [Cyl,lo_tab];exact q,?_⟩
  rw [← cyl_eq (image_local u.1 q (agreeCyl (sample_mem (Cyl y n))))]
  exact l

def Pull (x : Real M) (p : Fn M) (h w : N M) :=
  ∃ m, m < S (lo w) ∧ Covers p m (lo w) ∧ stage (Joint.test x) h m (image p (sample w))

def stream (x : Real M) (p : Fn M) (k : N M) :=
  if Pull x p (lo k) (hi k) then cp 1 (hi k) else cp 0 0

theorem streamPC (d : Computes (bit x) p) : Computes (bit x) (stream x p) := by
  have q : Check (bit x) (fun i => Pull x p (lo i) (hi i)) := by
    apply checkSome _ ident.right.left.succ
    apply (coversPC d ident.right ident.left.right.left).both
    have l : Computes (bit x) (fun i => Cyl x (hi i)) :=
      Computes.tab (r:=fun _ => bit x) ident.right ((Computes.self (bitIn x)).ap ident.right)
    apply (Joint.stage_check l ident.left.left ident.right
      (wordPC d ident.left.right ident.right)).congr
    intro i
    rw [← Joint.same_stage (agreeCyl (sample_mem _))]
    have a := agreeCyl (sample_mem (Cyl (image p (sample (hi (lo i)))) (hi i)))
    exact ⟨stageL _ _ _ _ _ (fun j l => (a j l).symm),stageL _ _ _ _ _ a⟩
  exact q.choose ((kon 1).pair ident.right) (kon _)

theorem pull_mark (e : Enumerates (stream x p) z) (h w : N M) :
    Mark z h w ↔ Pull x p h w := by
  rw [e]
  simp only [stream,lo_cp,hi_cp]
  constructor
  · rintro ⟨t,g⟩
    split at g
    · rw [← (cp_inj g).2];assumption
    exact (nz (cp_inj g).1.symm).elim
  exact fun u => ⟨w,ite_eq_left u⟩

theorem caught_pull (u : Inside p) (e : Enumerates (stream x p) z)
    (t : OpenAt (Joint.test x) i (image p a)) : OpenAt z i a := by
  obtain ⟨m,g⟩ := (covered _ _ _).mp t
  obtain ⟨n,v⟩ := covers u m
  refine ⟨Cyl a n,(pull_mark e _ _).mpr
    ⟨m,by rw [Cyl,lo_tab];exact ltS.mpr v.1,by rw [Cyl,lo_tab];exact v,?_⟩,own _ _⟩
  exact stageL _ _ _ _ _ (image_local u v (agreeCyl (sample_mem _))) g

theorem hit_pull (u : Inside p) (e : Enumerates (stream x p) z)
    (h : Hit z i n w) :
    ∃ m, Covers p m n ∧ stage (Joint.test x) i m (image p (sample w)) := by
  obtain ⟨a,rfl,v,l,t,c⟩ := h
  obtain ⟨m,_,d,g⟩ := (pull_mark e _ _).mp t
  have y := agreeCyl (sample_mem (Cyl a n))
  have k : Agree (sample v) (sample (Cyl a n)) (lo v) :=
    fun j r => ((sample_mem v).same c j r).trans (y j (tll r l))
  exact ⟨m,⟨ll d.1 l,fun _ r => tll (d.2 _ r) l⟩,
    stageL _ _ _ _ _ (image_local u d k) g⟩


def half (p : Fn M) (n w : N M) :=
  tape (fun j => if p j < n then bit (sample (lo w)) (p j) else bit (sample (hi w)) j)

theorem halfD (u : Inside p) (n : N M) (j : Num A I) :
    RV A (fun z => half p n (I z)) := by
  apply FnV.tape
  let k := Num.norm (V.last A)
  let v := (FnV.fixed u).call k
  exact Num.cond (v.lt (Num.const _)) (bitD (sampleD j.up.lo) v) (bitD (sampleD j.up.hi) k)

theorem half_bit (u : Inside p) (n w j : N M) :
    bit (half p n w) j =
      if p j < n then bit (sample (lo w)) (p j) else bit (sample (hi w)) j := by
  have v : Inside (fun i => if p i < n then bit (sample (lo w)) (p i) else bit (sample (hi w)) i) :=
    let k := Num.norm (V.root M)
    let l := (FnV.fixed u).call k
    graph_exists (Num.cond (l.lt (Num.const _)) (bitD (RV.const _) l) (bitD (RV.const _) k))
  rw [half,v.bit_tape]
  split <;> exact bit_bool _ _

def turn (w : N M) := cp (hi w) (lo w)

theorem half_recover (d : Inside p) (f : Inside q) (l : ∀ j, q (p j) = j)
    (e : Agree (half p n u) (half p n v) n)
    (g : Agree (half q n (turn u)) (half q n (turn v)) n) :
    Agree (sample (hi u)) (sample (hi v)) n := by
  intro j t
  by_cases h : p j < n
  · have a := g _ h
    simp only [half_bit f,l,t,ite_true,turn,lo_cp,hi_cp] at a
    exact a
  have a := e j t
  rw [half_bit d,half_bit d,ite_eq_right h,ite_eq_right h] at a
  exact a

theorem reindex_budget (d : Inside p) (f : Inside q)
    (l : ∀ j, q (p j) = j) (r : ∀ j, p (q j) = j)
    (e : Enumerates (stream x p) z) : Budget z := by
  intro i n
  let F := fun w => cp (Cyl (half p n w) n) (Cyl (half q n (turn w)) n)
  have g : Inside F :=
    let w := Num.norm (V.root M)
    graph_exists ((cylD (halfD d n w) (Num.const n)).cp
      (cylD (halfD f n (w.hi.cp w.lo)) (Num.const _)))
  apply ll _ (Joint.exact_mass x i n).2
  apply stretch_mono
  apply cancel_stretch (n:=n)
  apply (copy_count (hit_pred _ _ _) (hit_count _ _ _) _).le
    (copy_count (hit_pred _ _ _) (hit_count _ _ _) _) g
  · intro w a
    have t := (pair_data a).1
    obtain ⟨m,h,b⟩ := hit_pull d e t
    have y : Agree (image p (sample (lo w))) (half p n w) m := by
      intro j u
      rw [image_bit d,half_bit d,ite_eq_left (h.2 j u)]
    exact ⟨_,_,rfl,⟨_,rfl,stage_mono h.1 _ (stageL _ _ _ _ _ y b)⟩,_,rfl⟩
  intro a b y w v
  obtain ⟨j,k⟩ := cp_inj v
  have h : Agree (half p n a) (half p n b) n := agreeCyl (by rw [j];exact own _ _)
  have t : Agree (half q n (turn a)) (half q n (turn b)) n := agreeCyl (by rw [k];exact own _ _)
  obtain ⟨ay,by'⟩ := pair_data y
  obtain ⟨aw,bw⟩ := pair_data w
  have v := half_recover d f l h t
  have m : Agree (sample (lo a)) (sample (lo b)) n := by
    have e : ∀ i : N M, turn (turn i) = i := fun i => by
      simp only [turn,lo_cp,hi_cp,lohi]
    have q := half_recover f d r t (by rw [e,e];exact h)
    simpa only [turn,hi_cp] using q
  have s := lohi a
  rw [levelUnique (hit_level ay) (hit_level aw) m,levelUnique by' bw v,lohi] at s
  exact s.symm

theorem image_random (d : Computes (bit x) p) (f : Inside q)
    (l : ∀ j, q (p j) = j) (r : ∀ j, p (q j) = j) (y : MartinLof x a) :
    MartinLof x (image p a) := by
  obtain ⟨z,e⟩ := represents (streamPC d).1
  obtain ⟨i,t⟩ := y _ z (streamPC d) e (reindex_budget d.1 f l r e)
  exact (Joint.test_exact _ _).mpr (fun g => t (caught_pull d.1 e (g i)))

end MartinLR.Wang
