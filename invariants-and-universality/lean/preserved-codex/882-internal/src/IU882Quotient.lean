import IU882Statement
import IU823Interpret

open IU16410 IU823FO Classical
noncomputable section
namespace IU882
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

theorem collect_spec (p : M.obj → Prop) (h : ∃ b, ∀ x, M.mem x b ↔ p x)
    (x) : M.mem x (collect M p) ↔ p x := by
  obtain ⟨b,hb⟩ := h
  have e : collect M p = b := pick_spec hb fun z hz =>
    M.ext _ _ fun y => (hz y).trans (hb y).symm
  rw [e,hb]

theorem C_spec (x) : M.mem x (C M) ↔ ∃ y : Real M, x = y.v := by
  rw [C,M.power_spec]
  exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.sub⟩

theorem real_range (f : Real M → M.obj)
    (d : V (base M) (fun x => f (view M x))) :
    ∃ b, ∀ z, M.mem z b ↔ ∃ x : Real M, z = f x := by
  obtain ⟨b,h⟩ := replace (C M) d
  refine ⟨b,fun z => (h z).trans ⟨?_,?_⟩⟩
  · exact fun ⟨_,_,e⟩ => ⟨_,e⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,(C_spec _).mpr ⟨x,rfl⟩,by rw [view_eq]⟩

theorem deg_spec (d) : M.mem d (Deg M) ↔ ∃ x : Real M, d = degree x :=
  collect_spec _ (real_range degree (V.degree (RV.view (V.root M)))) d

theorem E0.refl (x : Real M) : E0 x x := ⟨0,fun _ _ => rfl⟩
theorem E0.symm {x y : Real M} (h : E0 x y) : E0 y x :=
  let ⟨n,e⟩ := h
  ⟨n,fun i l => (e i l).symm⟩
theorem E0.trans {x y z : Real M} (h : E0 x y) (k : E0 y z) : E0 x z := by
  obtain ⟨n,e⟩ := h
  obtain ⟨m,f⟩ := k
  exact ⟨plus n m,fun i l => (e i (ll (leP _ _) l)).trans (f i (ll (leQ _ _) l))⟩

variable {Γ : Type u} {A : Ctx M Γ} {a b : Γ → Real M}
theorem dE0 (h : RV A a) (k : RV A b) : D A (fun x => E0 (a x) (b x)) := by
  unfold E0
  apply D.exN
  apply D.allN
  have i := Num.norm (V.last A.up)
  exact ((Num.norm (V.last A)).up.le i).imp
    ((h.up.up.bit.call i).eq (k.up.up.bit.call i))

theorem cls_spec (x : Real M) (z) :
    M.mem z (cls x) ↔ ∃ y : Real M, z = y.v ∧ E0 x y := by
  apply collect_spec
  obtain ⟨b,h⟩ := sep (C M)
    (p:=fun v => ∃ y : Real M, v = y.v ∧ E0 x y)
    (by apply D.exR; exact ((V.root _).up.eq (RV.view (V.last _)).v).and
          (dE0 (RV.const x) (RV.view (V.last _))))
  refine ⟨b,fun v => (h v).trans ⟨And.right,fun e => ⟨?_,e⟩⟩⟩
  obtain ⟨y,rfl,_⟩ := e
  exact (C_spec _).mpr ⟨_,rfl⟩

theorem cls_eq (x y : Real M) : cls x = cls y ↔ E0 x y := by
  constructor
  · intro e
    have h := (cls_spec y _).mpr ⟨y,rfl,E0.refl _⟩
    rw [← e] at h
    obtain ⟨z,t,k⟩ := (cls_spec x _).mp h
    exact (Real.ext t).symm ▸ k
  · intro h
    apply M.ext
    intro z
    rw [cls_spec,cls_spec]
    exact ⟨fun ⟨w,d,l⟩ => ⟨w,d,h.symm.trans l⟩,fun ⟨w,d,l⟩ => ⟨w,d,h.trans l⟩⟩

theorem vCls (h : RV A a) : V A (fun t => cls (a t)) := by
  apply V.spec (r:=fun t s => ∀ z, M.mem z s ↔ ∃ y : Real M, z = y.v ∧ E0 (a t) y)
  · apply D.all
    apply D.iff ((V.last _).mem (V.last _).up)
    apply D.exR
    exact ((V.last _).up.eq (RV.view (V.last _)).v).and (dE0 h.up.up.up (RV.view (V.last _)))
  · exact fun t s => ⟨fun k => M.ext _ _ fun z => (k z).trans (cls_spec _ _).symm,
      by rintro rfl; exact cls_spec _⟩

theorem q_spec (q) : M.mem q (Q M) ↔ ∃ x : Real M, q = cls x :=
  collect_spec _ (real_range cls (vCls (RV.view (V.root M)))) q

/-- Even a nonstandard finite initial segment of a tape can be hardwired
as ONE model natural, by using the internal tab and look computations. -/
theorem E0.le {x y : Real M} (h : E0 x y) : TLe x y := by
  obtain ⟨n,e⟩ := h
  have idn := Computes.ident (o:=bit y)
  have p := (Computes.kon (tab n (bit x))).look idn
  apply (idn.iflt (Computes.kon n) p (Computes.self (bitIn y))).cong
  intro i
  split
  next u => exact look_tab (bitIn x) u
  next u => exact (e i ((split_lt i n).resolve_left u)).symm

theorem E0.translate {x y : Real M} (h : E0 x y) (a : Real M) :
    degree (join a x) = degree (join a y) := by
  apply (degree_eq _ _).mpr
  exact ⟨join_le (join_l _ _) (h.le.trans (join_r _ _)),
    join_le (join_l _ _) (h.symm.le.trans (join_r _ _))⟩

theorem row_comp (x : Real M) (i : N M) :
    Computes (bit x) (fun j => bit x (cp i j)) :=
  (Computes.self (bitIn x)).ap ((Computes.kon i).pair Computes.ident)
theorem row_bit (x : Real M) (i j : N M) : bit (row x i) j = bit x (cp i j) :=
  ((row_comp x i).1.bit_tape j).trans (bit_bool _ _)
theorem E0.rows {x y : Real M} (h : E0 x y) (i : N M) : E0 (row x i) (row y i) := by
  obtain ⟨n,e⟩ := h
  exact ⟨n,fun j l => by rw [row_bit,row_bit,e _ (ll l (cpR i j))]⟩
theorem vRow {i : Γ → N M} (h : RV A a) (k : Num A i) :
    RV A (fun t => row (a t) (i t)) :=
  FnV.tape (t:=fun t j => bit (a t) (cp (i t) j))
    (h.up.bit.call (k.up.cp (Num.norm (V.last _))))

end IU882
