import IU622Compact
open IU16410 IU823FO Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622F
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

theorem closed_image {C F P x : M.obj} (hc : CantorDomain M C)
    (hf : IU622.Embeds (native M) F C) (hp : IU622.Image (native M) F C P)
    (hx : M.mem x C)
    (h : ∀ n : N M, ∃ y, M.mem y P ∧ IU622.Agree (native M) x y n.v) : M.mem x P := by
  have root : live M C F x 0 0 := by
    intro l
    obtain ⟨y,hy,u⟩ := h l
    obtain ⟨t,ht,rfl⟩ := (hp _).mp hy
    exact ⟨t,ht,iter_zero _ (s:=fun i w => cp (val M t i) w)
          (by intro Γ A i j p q; exact (Num.val (V.const _) p).cp q),
      ((addr_agree hc hx (hf.1.2 t ht).1 _).mpr u).symm⟩
  obtain ⟨z,hz,k⟩ := live_path hc root
  refine (hp _).mpr ⟨z,hz,val_ext ((hc _).mp (hf.1.2 z hz).1) ((hc _).mp hx) ?_⟩
  intro i
  obtain ⟨m,hm,b⟩ := hf.2.2 z hz _ (S i).ok
  obtain ⟨t,ht,u,v⟩ := k ⟨m,hm⟩ (S i)
  have q := b t ht ((addr_agree hc hz ht ⟨m,hm⟩).mp u.symm)
  have e := (addr_agree hc (hf.1.2 _ hz).1 (hf.1.2 _ ht).1 (S i)).mpr q
  exact (addr_eq _).mp (e.trans v) _ (next i)

theorem neighbor {C z : M.obj} (hc : CantorDomain M C) (hz : M.mem z C) (n : N M) :
    ∃ t, M.mem t C ∧ t ≠ z ∧ IU622.Agree (native M) z t n.v := by
  let a := fun i => if i < n then val M z i else toggle (val M z n)
  have ha : Inside a := graph_exists (by unfold a toggle; fd)
  let t := cantor (tape a)
  have ht : M.mem t C := (hc _).mpr (cantor_ok _)
  have p : val M t = bit (tape a) := (cantor_graph _).fun_eq
  refine ⟨t,ht,?_,(addr_agree hc hz ht _).mp ((addr_eq _).mpr ?_)⟩
  · intro eq
    have u : val M t n = val M z n := congrArg (fun k => val M k n) eq
    rw [p,ha.bit_tape,show a n = toggle (val M z n) from ite_eq_right (ir _)] at u
    exact different _ u
  · intro i hi
    rw [p,ha.bit_tape,show a i = val M z i from ite_eq_left hi,(val_binary ((hc _).mp hz) _).1]

theorem copy_perfect {C P : M.obj} (hc : CantorDomain M C)
    (p : IU622.CantorCopy (native M) C P) : Perfect M C P := by
  obtain ⟨F,hF,hP⟩ := p
  refine ⟨?_,?_,fun _ hx => closed_image hc hF hP hx,?_⟩
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := (hP _).mp hx
    exact (hF.1.2 _ ht).1
  · let r : Real M := tape (fun _ => 0)
    exact ⟨_,(hP _).mpr ⟨cantor r,(hc _).mpr (cantor_ok _),rfl⟩⟩
  · intro x hx n
    obtain ⟨t,ht,rfl⟩ := (hP _).mp hx
    obtain ⟨m,hm,k⟩ := hF.2.2 _ ht _ n.ok
    obtain ⟨u,hu,ne,e⟩ := neighbor hc ht ⟨m,hm⟩
    exact ⟨_,(hP _).mpr ⟨u,hu,rfl⟩,fun a => ne (hF.2.1 _ _ hu ht a),k u hu e⟩

end IU622F
