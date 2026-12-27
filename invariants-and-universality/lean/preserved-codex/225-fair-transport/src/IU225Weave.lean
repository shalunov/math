import IU225Permute
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Shuffle
open IU225.Avoid IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

variable {n i j k u : N M}
variable {Γ : Type u} {A : Ctx M Γ}

def addr (n i k : N M) :=
  iter k (fun j x => if j = 0 then k else if i = j then S (ev k) else ev x) n
theorem addrN {n i k : Γ → N M} (a : Num A n) (b : Num A i) (c : Num A k) :
    Num A (fun t => addr (n t) (i t) (k t)) := by unfold addr ev; fx
theorem addrS (n i k : N M) :
    addr (S n) i k = if n = 0 then k else if i = n then S (ev k) else ev (addr n i k) :=
  iter_succ _ (s:=fun j x => if j = 0 then k else if i = j then S (ev k) else ev x)
    (by intro C D l t h w; unfold ev; fd) _
theorem addrOne (i k : N M) : addr 1 i k = k := by rw [show (1 : N M) = S 0 from rfl,addrS,ite_eq_left rfl]
theorem addrOld (p : 0 < n) (h : i < n) (k : N M) :
    addr (S n) i k = ev (addr n i k) := by
  rw [addrS,ite_eq_right (Ne.symm (ne_of_lt p)),ite_eq_right (ne_of_lt h)]
theorem addrNew (p : 0 < n) (k : N M) : addr (S n) n k = S (ev k) := by
  rw [addrS,ite_eq_right (Ne.symm (ne_of_lt p)),ite_eq_left rfl]

theorem addr_inj (h : i < n) (q : j < n) (e : addr n i k = addr n j u) :
    i = j ∧ k = u := by
  apply D.ind (r:=fun n => ∀ i j : N M, i < n → j < n →
    addr n i k = addr n j u → i = j ∧ k = u) _ _ _ n i j h q e
  · repeat' first | with_reducible apply addrN | fo4
  · exact fun i _ hi => (lt0 i hi).elim
  intro m ih i j hi hj w
  rcases zle m with z|p
  · rw [← z] at hi hj w
    rw [addrS,addrS,ite_eq_left rfl,ite_eq_left rfl] at w
    exact ⟨(anti (ltS.mp hi) (zle _)).trans (anti (ltS.mp hj) (zle _)).symm,w⟩
  have d := congrArg div2 w
  rcases ltS.mp hi with rfl|a <;> rcases ltS.mp hj with rfl|b
  · rw [addrNew p,addrNew p,div_odd,div_odd] at d
    exact ⟨rfl,(cp_inj d).1⟩
  · rw [addrNew p,addrOld p b,div_odd,div_even] at d
    exact (nz (cp_inj d).2).elim
  · rw [addrOld p a,addrNew p,div_even,div_odd] at d
    exact (nz (cp_inj d).2.symm).elim
  · rw [addrOld p a,addrOld p b,div_even,div_even] at d
    exact ih _ _ a b (cp_inj d).1

theorem addr_onto (p : 0 < n) (t : N M) : ∃ i k, i < n ∧ addr n i k = t := by
  apply D.ind (r:=fun n => 0 < n → ∀ t, ∃ i k, i < n ∧ addr n i k = t)
    _ (fun h => (lt0 _ h).elim) _ n p t
  · repeat' first | with_reducible apply addrN | fo4
  intro m ih _ z
  rcases zle m with w|h
  · rw [← w]; exact ⟨0,z,IU823FO.next _,addrOne _ _⟩
  rcases parity z with ⟨k,rfl|rfl⟩
  · obtain ⟨i,l,u,rfl⟩ := ih h k
    exact ⟨_,_,ltS.mpr (.inr u),addrOld h u l⟩
  · exact ⟨_,_,IU823FO.next _,addrNew h k⟩

def Weave (r s : Real M) (f : M.obj) (n : N M) :=
  ∀ i, i < n → ∀ k, bit s (addr n i k) = bit (row r (val M f i)) k

theorem bitN {x : Γ → Real M} {j : Γ → N M} (v : RV A x) (h : Num A j) :
    Num A (fun t => bit (x t) (j t)) := v.bit.call h
theorem weaveD (r : Real M) (f : M.obj) {s : Γ → Real M} {n : Γ → N M}
    (v : RV A s) (h : Num A n) : D A (fun t => Weave r (s t) f (n t)) := by
  unfold Weave
  apply D.allN; apply D.imp; · fd
  apply D.allN; apply Num.eq
  · apply bitN v.up.up; apply addrN <;> fd
  · apply bitN (rowV (RV.const r) (by fd)); fd

theorem splitReal (s : Real M) :
    ∃ a b : Real M, s = join a b ∧
      (∀ i, bit a i = bit s (ev i)) ∧ (∀ i, bit b i = bit s (S (ev i))) := by
  have make (f : Fn M) (d : Inside f) : ∃ a : Real M, ∀ i, bit a i = bit s (f i) := by
    obtain ⟨g,rfl⟩ := d.repr
    have z := graph_exists (t:=fun i => bit s (val M g i)) (by unfold bit; fd)
    exact ⟨_,fun i => (z.bit_tape i).trans (bit_bool _ _)⟩
  obtain ⟨a,u⟩ := make ev (graph_exists (by unfold ev; fd))
  obtain ⟨b,v⟩ := make (fun i => S (ev i)) (graph_exists (by unfold ev; fd))
  refine ⟨a,b,Real.by_bit (fun i => ?_),u,v⟩
  rcases parity i with ⟨k,rfl|rfl⟩
  · exact (u k).symm.trans (join_spec a b k).1.symm
  · exact (v k).symm.trans (join_spec a b k).2.symm

theorem weave_le (r : Real M) (f : M.obj) (n : N M) (p : 0 < n)
    (s : Real M) (u : Weave r s f n) (z : Real M) :
    TLe s z ↔ ∀ i, i < n → TLe (row r (val M f i)) z := by
  apply D.ind (r:=fun n => 0 < n → ∀ s : Real M, Weave r s f n →
    (TLe s z ↔ ∀ i, i < n → TLe (row r (val M f i)) z)) _ _ _ n p s u
  · repeat' first | with_reducible apply weaveD | with_reducible apply rowV | wstep
  · exact fun h => (lt0 _ h).elim
  intro m ih pos t w
  rcases zle m with e|q
  · rw [← e] at w ⊢
    have eq : t = row r (val M f 0) := Real.by_bit (fun i =>
      by have h := w 0 (IU823FO.next 0) i; rw [addrS,ite_eq_left rfl] at h; exact h)
    rw [eq]
    exact ⟨fun h i hi => by rw [anti (ltS.mp hi) (zle _)]; exact h,
      fun h => h 0 (IU823FO.next _)⟩
  obtain ⟨a,b,rfl,d,v⟩ := splitReal t
  have old : Weave r a f m := by
    intro i hi k; rw [d,← addrOld q hi]; exact w _ (ltS.mpr (.inr hi)) k
  have last : b = row r (val M f m) := by
    apply Real.by_bit; intro k; rw [v,← addrNew q]; exact w _ (IU823FO.next _) k
  constructor
  · intro l i hi
    rcases ltS.mp hi with rfl|h
    · rw [← last]; exact (join_r _ _).trans l
    · exact (ih q _ old).mp ((join_l _ _).trans l) i h
  · intro l
    exact join_le ((ih q _ old).mpr fun i h => l i (ltS.mpr (.inr h)))
      (by rw [last]; exact l _ (IU823FO.next _))
end IU225.Shuffle
