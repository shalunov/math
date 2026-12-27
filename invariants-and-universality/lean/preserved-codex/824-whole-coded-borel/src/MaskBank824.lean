import DenseMask824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open IU16410 IU823FO IU821FO IU8111DC.Packed IU824Pick
namespace Brief824.Degree
open Relative
universe u
variable {M : Sets.{u}}

def affordable (M : Sets.{u}) (k : M.obj) (P : M.obj → Prop) :=
  ∃ U, smallOpen M U k ∧ ∀ x, real M x → P x → openCover M U x

def closeBit (M : Sets.{u}) (q p k i : M.obj) :=
  affordable M k (fun x => ¬(event M p x ↔ eval M q x x i))

/-- The rows of one code enumerate the finite masks. The same code works
for all Borel events and every precision in the model. -/
theorem mask_bank (h : ZF M) (z : choice M) :
    ∃ q, Brief824.code M q ∧ ∀ p, Brief824.code M p →
      ∀ k, nat M k → ∃ i, nat M i ∧ closeBit M q p k i := by
  let A := modelOf h
  obtain ⟨B,m⟩ := mark_set (M:=A) Mask
    (maskD (Num.norm (V.root A)).lo (Num.norm (V.root A)).hi)
  obtain ⟨q,cq,g⟩ := donor_open_family h B
  refine ⟨q,cq,?_⟩
  intro p cp k nk
  obtain ⟨i,⟨E,b,t⟩,_⟩ := event_mask h (dc_of_choice (M:=A) z) cp ⟨k,nk⟩
  obtain ⟨U,s,y⟩ := move_open_bound h b
  refine ⟨_,i.ok,U,s,?_⟩
  intro x rx r
  let a := streamReal A x
  have e : graphOf (bit a) = x := graph_streamReal (M:=A) h rx
  have d : OpenAt B i a ↔ Banned i a := by simp only [OpenAt,Banned,m]
  rw [← e] at r ⊢
  exact (y a).mpr (t a fun v => r (v.trans (d.symm.trans (g a i).symm)))

theorem affordable_union (h : ZF M) (z : choice M) {k : M.obj} (nk : nat M k)
    {P R : M.obj → Prop} (a : affordable M (M.succ k) P) (b : affordable M (M.succ k) R) :
    affordable M k (fun x => P x ∨ R x) := by
  obtain ⟨U,c,u⟩ := a
  obtain ⟨V,d,v⟩ := b
  refine ⟨cup M U V,?_,?_⟩
  · intro n nn
    obtain ⟨X,x,j⟩ := c n nn
    obtain ⟨Y,y,l⟩ := d n nn
    refine ⟨_,?_,packs_union h z nk nn j l⟩
    rintro w ⟨mw,s,m,i,b'⟩
    exact (cup_ok h ..).mpr (((cup_ok h ..).mp i).imp
      (fun a' => x _ ⟨mw,s,m,a',b'⟩) (fun b'' => y _ ⟨mw,s,m,b'',b'⟩))
  · rintro x rx (p|r)
    · obtain ⟨s,n,i,e⟩ := u x rx p
      exact ⟨s,n,(cup_ok h ..).mpr (.inl i),e⟩
    · obtain ⟨s,n,i,e⟩ := v x rx r
      exact ⟨s,n,(cup_ok h ..).mpr (.inr i),e⟩
end Brief824.Degree
