import IU222CarryCore
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {b d p q e i : N M} {r s x E : Real M}

def change (b w : N M) (r : Real M) := addBits r (clip b (unword w))

theorem change_agree (b w m : N M) : AtLevel (change b w) m :=
  fun _ _ => ⟨fun h => add_cancel h (fun _ _ => rfl),fun h => add_move h (fun _ _ => rfl)⟩

theorem change_degree (b w : N M) (x r : Real M) :
    degree (join x r) = degree (join x (change b w r)) := by
  apply jcong rfl
  apply tail_degree
  refine ⟨b,fun i l => Eq.symm ?_⟩
  exact zero_bit (by rw [clip_bit,ite_eq_right (nlt l)])

theorem prefix_transitive (b : N M) (r s : Real M) :
    ∃ w, Level b w ∧ Agree (change b w r) s b ∧ TailEq (change b w r) r := by
  let w := Cyl (addBits s r) b
  refine ⟨w,⟨_,rfl⟩,?_,⟨b,fun _ l => zero_bit (by rw [clip_bit,ite_eq_right (nlt l)])⟩⟩
  intro i h
  have a := agreeCyl (unword_cyl (Cyl (addBits s r) b))
  rw [change,add_bit,clip_bit,ite_eq_left h]
  unfold w
  rw [← a _ h,add_bit]
  rcases bit_cases s i with l|l <;> rcases bit_cases r i with t|t <;>
    simp [l,t,nz,Ne.symm nz]

def affine (b d p q e : N M) (r : Real M) :=
  if p < d ∧ q < d then shear b d p q e r else change b e r

def commandAt (b d p q e : N M) := cp b (cp d (cp p (cp q e)))
def act (u : N M) := affine (lo u) (lo (hi u)) (lo (hi (hi u)))
  (lo (hi (hi (hi u)))) (hi (hi (hi (hi u))))

theorem acts : Signals M (@act M) := by
  intro Γ A i r u a
  let b := u.lo
  let d := u.hi.lo
  let p := u.hi.hi.lo
  let q := u.hi.hi.hi.lo
  let e := u.hi.hi.hi.hi
  unfold act affine RV
  simp only [apply_ite Real.v]
  exact V.ite ((p.lt d).and (q.lt d)) (shearD b d p q e a).v
    (addD a (clipD b (unwordD e))).v

theorem act_shear (h : p < d) (l : q < d) (b e : N M) :
    act (commandAt b d p q e) = shear b d p q e := by
  funext r; simp only [act,commandAt,lo_cp,hi_cp,affine,h,l,and_self,ite_true]

theorem act_prefix (b w : N M) : act (commandAt b 0 0 0 w) = change b w := by
  funext r; simp [act,commandAt,affine,ir]

theorem act_levels (i : N M) : CofinalLevels (act i) := by
  unfold act affine
  by_cases h : lo (hi (hi i)) < lo (hi i) ∧ lo (hi (hi (hi i))) < lo (hi i)
  · simp only [ite_eq_left h]
    exact shear_cofinal h.1 h.2 _ _
  simp only [ite_eq_right h]
  exact fun k => ⟨k,refl _,change_agree _ _ k⟩

theorem act_degree (x r : Real M) (i : N M) :
    degree (join x r) = degree (join x (act i r)) := by
  unfold act affine
  split
  · next h => exact shear_degree h.1 h.2 _ _ _ _
  exact change_degree _ _ _ _

theorem act_reverse (i : N M) : ∃ j, (∀ r, act j (act i r) = r) ∧
    (∀ r, act i (act j r) = r) := by
  let b := lo i
  let d := lo (hi i)
  let p := lo (hi (hi i))
  let q := lo (hi (hi (hi i)))
  let e := hi (hi (hi (hi i)))
  by_cases h : p < d ∧ q < d
  · have eq : act i = shear b d p q e := funext fun _ => ite_eq_left h
    refine ⟨commandAt b d p q (bx e 1),?_⟩
    rw [eq,act_shear h.1 h.2]
    refine ⟨shear_reverse h.1 h.2 _ _,fun r => ?_⟩
    have t (s) := shear_reverse h.1 h.2 b (bx e 1) s
    have u := t (shear b d p q e (shear b d p q (bx e 1) r))
    rw [shear_reverse h.1 h.2 b e,t] at u
    exact u.symm
  have eq : act i = change b e := funext fun _ => ite_eq_right h
  exact ⟨i,by rw [eq]; exact ⟨fun _ => cancel_add _ _,fun _ => cancel_add _ _⟩⟩

def Safe (E : Real M) := Clear act E

theorem safe_edge (x : Real M) (h : Safe E r) (i : N M) :
    Edge x E r (act i r) ∧ Safe E (act i r) :=
  ⟨⟨clear_good acts h,clear_good acts (clear_step acts h i),act_degree _ _ _⟩,
    clear_step acts h i⟩

theorem safe_iff (E r : Real M) (i : N M) : Safe E (act i r) ↔ Safe E r := by
  obtain ⟨j,h,_⟩ := act_reverse i
  exact ⟨fun u => h r ▸ (show Safe E (act j (act i r)) from clear_step acts u _),
    fun u => clear_step acts u _⟩

theorem safe_code (ad : AD M) (z : Small E) :
    AE M (Safe E) ∧ ConullOn (Safe E) ∧
    ∃ W : Real M, ∀ r, Safe E r ↔ ∀ i, ∃ k, ¬OpenAt W (cp i k) r := by
  obtain ⟨a,c,w,_⟩ := clear_core ad acts act_levels z
  exact ⟨a,c,w⟩

theorem pull_borel (G : M.obj) {C : Real M} (h : Borel G C) (i : N M) :
    ∃ U : Real M, ∃ H : M.obj, Borel H U ∧
      (∀ r s, Rel H r s ↔ Rel G (act i r) s) ∧
      ∀ k r, OpenAt U k r ↔ OpenAt C k (act i r) := by
  obtain ⟨U,z⟩ := open_code (F:=fun j r => OpenAt C j (act i r))
    (fun j r => openD (RV.const _) j (acts (Num.const _) r))
    (fun _ => cofinal_overt (act_levels i) (openO _ _))
  obtain ⟨H,t⟩ := graph_of_code U
  refine ⟨U,H,t,fun r s => ?_,z⟩
  simp only [read_rel t.1,read_rel h.1,Reads,z]

end IU222FO.Decode
