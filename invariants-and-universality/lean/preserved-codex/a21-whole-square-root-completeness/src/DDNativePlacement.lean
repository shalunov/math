import DDNativeWord

namespace ToralAbC.Nested.Descent.Shift.Paired.Native

variable {α : Type}

def catRaw {N : Nat} (f : Fin N → List α) : List α := (List.ofFn f).flatten

theorem catRaw_length {N q : Nat} (f : Fin N → List α)
    (h : ∀ i, (f i).length = q) : (catRaw f).length = N*q := by
  induction N with
  | zero => simp [catRaw]
  | succ n ih =>
    rw [catRaw,List.ofFn_succ,List.flatten_cons,List.length_append,h]
    change q + (catRaw (fun i => f i.succ)).length = _
    rw [ih _ fun i => h i.succ,Nat.succ_mul,Nat.add_comm]

theorem catRaw_get {N q : Nat} (f : Fin N → List α)
    (h : ∀ i, (f i).length = q) (a : Fin N) {b : Nat} (hb : b < q) :
    (catRaw f)[a.val*q+b]? = (f a)[b]? := by
  induction N with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) a
    · simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add,catRaw,List.ofFn_succ,List.flatten_cons]
      exact List.getElem?_append_left (by rwa [h])
    · simp only [Fin.val_succ,catRaw,List.ofFn_succ,List.flatten_cons]
      rw [List.getElem?_append_right (by rw [h,Nat.succ_mul]; omega),h]
      rw [show (i.val+1)*q+b-q = i.val*q+b by rw [Nat.succ_mul]; omega]
      exact ih _ (fun j => h j.succ) i

def blockRaw (b e : α) (q l s : Nat) (w : List α) :=
  List.replicate (q-s) b ++ (repeatRaw (l-1) w ++ List.replicate s e)

theorem blockRaw_length {q l s : Nat} (b e : α) (w : List α)
    (hw : w.length = q) (hl : 1 ≤ l) (hs : s ≤ q) :
    (blockRaw b e q l s w).length = l*q := by
  rw [blockRaw,List.length_append,List.length_append,List.length_replicate,
    repeatRaw_length,List.length_replicate,hw]
  have ht : (l-1)*q+q = l*q := by
    rw [← Nat.succ_mul]
    congr
    omega
  omega

def parentRaw {M B C : Nat} (b e : α) (q l : Nat)
    (rho : Fin M → Fin B → Nat) (w : Fin B → Fin C → List α) : List α :=
  catRaw fun m => catRaw fun d => catRaw fun z => blockRaw b e q l (rho m d) (w d z)

theorem parentRaw_length {M B C q l : Nat} (b e : α)
    (rho : Fin M → Fin B → Nat) (w : Fin B → Fin C → List α)
    (hw : ∀ d z, (w d z).length = q) (hl : 1 ≤ l) (hs : ∀ m d, rho m d ≤ q) :
    (parentRaw b e q l rho w).length = M*(B*(C*(l*q))) := by
  exact catRaw_length _ fun m => catRaw_length _ fun d =>
    catRaw_length _ fun z => blockRaw_length b e _ (hw d z) hl (hs m d)

def cellBase {M B C : Nat} (q l : Nat) (m : Fin M) (d : Fin B) (z : Fin C) :=
  ((m.val*B+d.val)*C+z.val)*l*q

theorem cellBase_expand {M B C : Nat} (q l : Nat) (m : Fin M) (d : Fin B) (z : Fin C) :
    cellBase q l m d z = m.val*(B*(C*(l*q))) + (d.val*(C*(l*q)) + z.val*(l*q)) := by
  simp only [cellBase,Nat.add_mul,Nat.mul_assoc]
  ac_rfl

theorem parentRaw_get {M B C q l : Nat} (b e : α)
    (rho : Fin M → Fin B → Nat) (w : Fin B → Fin C → List α)
    (hw : ∀ d z, (w d z).length = q) (hl : 1 ≤ l) (hs : ∀ m d, rho m d ≤ q)
    (m : Fin M) (d : Fin B) (z : Fin C) {u : Nat} (hu : u < l*q) :
    (parentRaw b e q l rho w)[cellBase q l m d z + u]? =
      (blockRaw b e q l (rho m d) (w d z))[u]? := by
  have hz' := digit_bound z.isLt hu
  have hd' := digit_bound d.isLt hz'
  rw [parentRaw,cellBase_expand,Nat.add_assoc,Nat.add_assoc]
  rw [catRaw_get _ (fun m => catRaw_length _ fun d =>
      catRaw_length _ fun z => blockRaw_length b e _ (hw d z) hl (hs m d)) m hd']
  rw [catRaw_get _ (fun d => catRaw_length _ fun z =>
      blockRaw_length b e _ (hw d z) hl (hs m d)) d hz']
  exact catRaw_get _ (fun z => blockRaw_length b e _ (hw d z) hl (hs m d)) z hu

theorem parentRaw_window {M B C q l k r : Nat} (b e : α)
    (rho : Fin M → Fin B → Nat) (w : Fin B → Fin C → List α)
    (hw : ∀ d z, (w d z).length = q) (hs : ∀ m d, rho m d < q)
    (m : Fin M) (d : Fin B) (z : Fin C) (hk : 2 ≤ k) (hk' : k+3 ≤ l)
    (hr : r < q) {t : Int} (ht : -(q:Int) ≤ t) (ht' : t ≤ q) :
    (parentRaw b e q l rho w)[((tick B C l q m.val d.val z.val k r : Nat) + t : Int).toNat]? =
      (w d z)[(((r:Int)+(rho m d:Int)+t)%q).toNat]? := by
  let p : Int := (k:Int)*q + r + t
  let C₀ : Nat := cellBase q l m d z
  have h₀ := inside_repeat (s:=rho m d) hk hk' hr (hs m d) ht ht'
  have hc : (rho m d : Int) < q := by exact_mod_cast hs m d
  have hn : 0 ≤ p := by dsimp [p]; omega
  have hp : p.toNat < l*q := by
    have he : ((l : Int)-1)*q = (l:Int)*q - q := by rw [Int.sub_mul,Int.one_mul]
    rw [he] at h₀
    have h₁ : (p.toNat:Int) < ((l*q:Nat):Int) := by
      rw [Int.toNat_of_nonneg hn,Int.natCast_mul]
      dsimp [p]
      omega
    exact_mod_cast h₁
  have htick : tick B C l q m.val d.val z.val k r = C₀ + k*q + r := by
    simp only [tick,C₀,cellBase,Nat.add_mul]
  have htick' : (((tick B C l q m.val d.val z.val k r : Nat) : Int)+t).toNat = C₀+p.toNat := by
    rw [htick]
    dsimp [p]
    try simp only [Int.natCast_add,Int.natCast_mul] at *
    omega
  rw [htick',parentRaw_get b e rho w hw (by omega) (fun a d => Nat.le_of_lt (hs a d)) m d z hp]
  exact get_sheltered b e (hw d z) hk hk' hr (hs m d) ht ht'

#print axioms parentRaw_get
#print axioms parentRaw_window
end ToralAbC.Nested.Descent.Shift.Paired.Native
