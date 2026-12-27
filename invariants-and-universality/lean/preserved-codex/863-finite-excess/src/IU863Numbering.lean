import IU863Escape
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Chart
variable {G K P Q : M.obj} {C E a b r : Real M} {n i j : N M}

def Carrier (G : M.obj) (E r : Real M) (i : N M) (K : M.obj) :=
  ∀ z, M.mem z K ↔ ∃ a, z = a.v ∧ Inverse G E r i a

theorem carrierD (G : M.obj) (E : Real M) {i : Γ → N M}
    (v : RV A x) (h : Num A i) (u : V A f) :
    D A (fun p => Carrier G E (x p) (i p) (f p)) := by
  apply D.all
  apply D.iff ((V.last _).mem u.up)
  apply D.exR
  let t := RV.view (V.last A.up)
  exact ((V.last A).up.eq t.v).and (inverseD _ _ v.up.up h.up.up t)

theorem carrier_exists (G : M.obj) (E r : Real M) (i : N M) :
    ∃ K, Carrier G E r i K := by
  obtain ⟨K,t⟩ := sep (M.power M.omega) (p:=fun z =>
    ∃ a, z = a.v ∧ Inverse G E r i a) (by
      apply D.exR
      let u := RV.view (V.last (base M))
      exact ((V.root _).up.eq u.v).and (inverseD _ _ (RV.const _) (Num.const _) u))
  refine ⟨K,fun z => (t z).trans ⟨And.right,fun v => ⟨?_,v⟩⟩⟩
  obtain ⟨a,rfl,_⟩ := v
  exact (M.power_spec _ _).mpr a.sub

theorem Carrier.holds (h : Carrier G E r i K) (m : M.mem a.v K) :
    Inverse G E r i a := by
  obtain ⟨b,e,t⟩ := (h _).mp m
  rwa [Real.ext e]

def Alone (C E : Real M) (P : M.obj) (a : Real M) (m : N M) :=
  M.mem a.v P ∧ ∀ b : Real M, M.mem b.v P → Near C E a b m → b.v = a.v

def Label (G : M.obj) (C E a r : Real M) (i t : N M) :=
  ∃ K P, Carrier G E r i K ∧ Stage C E K P ∧
    ∃ m, Alone C E P a m ∧ t = cp (bit a 0) (cp i (name C E a m))

theorem aloneD (C E : Real M) {i : Γ → N M} (p : V A f) (v : RV A x) (h : Num A i) :
    D A (fun t => Alone C E (f t) (x t) (i t)) := by
  apply D.and (v.v.mem p)
  apply allR
  let u := RV.view (V.last A)
  exact (u.v.mem p.up).imp ((nearD C E v.up u h.up).imp (u.v.eq v.up.v))

theorem labelD (G : M.obj) (C E : Real M) {i j : Γ → N M}
    (v : RV A x) (w : RV A y) (h : Num A i) (u : Num A j) :
    D A (fun t => Label G C E (x t) (y t) (i t) (j t)) := by
  apply D.ex; apply D.ex
  apply D.and (carrierD _ _ w.up.up h.up.up (V.last A).up)
  apply D.and (stageD' C E (V.last A).up (V.last A.up))
  apply D.exN
  let q := Num.norm (V.last A.up.up)
  let p := v.up.up.up
  exact (aloneD C E (V.last A.up).up p q).and (u.up.up.up.eq
    ((bitD p (Num.const _)).cp (h.up.up.up.cp (nameD C E p q))))

theorem label_exists (d : Borel G C) (h : CountableFibers E G n)
    (v : Tagged E G n a r i) : ∃ t, Label G C E a r i t := by
  obtain ⟨K,k⟩ := carrier_exists G E r i
  obtain ⟨t,e⟩ := h r
  have cover (x) (hx : Inverse G E r i x) : ∃ j, col t j = x := by
    obtain ⟨p,l,_⟩ := e x r i ⟨hx.1,v.2.1,hx.2⟩ rfl
    exact ⟨_,l⟩
  obtain ⟨P,p,l,o⟩ := last_stage C E ((k _).mpr ⟨a,rfl,v.1,v.2.2⟩)
  have b := o.resolve_right (isolated d l (fun _ u => k.holds (p.1 _ u)) cover)
  rw [view_eq] at b
  obtain ⟨m,z⟩ := not_forall.mp b
  exact ⟨_,K,P,k,p,m,⟨l,fun y u f => Classical.byContradiction
    (fun ne => z ⟨y,u,ne,f⟩)⟩,rfl⟩

theorem label_inj {t : N M} (h : Label G C E a r i t)
    (k : Label G C E b r j t) : a = b ∧ i = j := by
  obtain ⟨K,P,v,d,m,u,rfl⟩ := h
  obtain ⟨L,Q,w,e,l,p,z⟩ := k
  obtain ⟨rfl,y⟩ := cp_inj (cp_inj z).2
  obtain ⟨rfl,f⟩ := same_name y
  have h : K = L := M.ext _ _ (fun x => (v x).trans (w x).symm)
  subst L
  refine ⟨Real.ext ?_,rfl⟩
  rcases comparable d e with q|q
  · exact p.2 _ (q _ u.1) f.symm
  exact (u.2 _ (q _ p.1) f).symm

def tag (G : M.obj) (C E a r : Real M) (i : N M) :=
  minim (Label G C E a r i)

theorem tagD (G : M.obj) (C E : Real M) {i : Γ → N M}
    (v : RV A x) (w : RV A y) (h : Num A i) :
    Num A (fun t => tag G C E (x t) (y t) (i t)) :=
  minD (P:=fun t => Label G C E (x t) (y t) (i t))
    (labelD _ _ _ v.up w.up h.up (Num.norm (V.last _)))

theorem tag_spec (d : Borel G C) (h : CountableFibers E G n)
    (v : Tagged E G n a r i) : Label G C E a r i (tag G C E a r i) :=
  (min_spec (P:=Label G C E a r i)
    (fun j => labelD _ _ _ (RV.const _) (RV.const _) (Num.const _) j)
    (label_exists d h v)).1

def recover (G : M.obj) (C E r : Real M) (t : N M) :=
  view M (pick M.empty (fun z => ∃ a i, z = a.v ∧ Label G C E a r i t))

theorem recoverD (G : M.obj) (C E : Real M) {i : Γ → N M}
    (w : RV A x) (v : Num A i) : RV A (fun t => recover G C E (x t) (i t)) := by
  apply RV.view
  apply V.pick (r:=fun t z => ∃ a j, z = a.v ∧ Label G C E a (x t) j (i t)) (V.const _)
  apply D.exR; apply D.exN
  let b := RV.view (V.last A.up).up
  exact ((V.last A).up.up.eq b.v).and
    (labelD _ _ _ b w.up.up.up (Num.norm (V.last _)) v.up.up.up)

theorem recover_label {t : N M} (u : Label G C E a r i t) :
    recover G C E r t = a ∧ lo t = bit a 0 ∧ lo (hi t) = i := by
  have k : pick M.empty (fun z => ∃ b j, z = b.v ∧ Label G C E b r j t) = a.v := by
    apply pick_spec (p:=fun z => ∃ b j, z = b.v ∧ Label G C E b r j t) ⟨a,i,rfl,u⟩
    rintro _ ⟨b,j,rfl,v⟩
    exact congrArg Real.v (label_inj v u).1
  refine ⟨by rw [recover,k,view_eq],?_⟩
  obtain ⟨_,_,_,_,_,_,rfl⟩ := u
  rw [lo_cp,hi_cp,lo_cp]; exact ⟨rfl,rfl⟩
end Chart

/-- One internal graph on ordered pairs (record, numerical tag).
The tag gives the leading source bit and the supplied column number,
and the graph recovers the entire source uniquely. -/
theorem numbered_inverse {n : N M} {G : M.obj} {C E : Real M}
    (d : Borel G C) (h : CountableFibers E G n) :
    ∀ a r i, Tagged E G n a r i →
      let t := Chart.tag G C E a r i
      Chart.recover G C E r t = a ∧ lo t = bit a 0 ∧ lo (hi t) = i :=
  fun _ _ _ m => Chart.recover_label (Chart.tag_spec d h m)

end IU863.Labels
end
