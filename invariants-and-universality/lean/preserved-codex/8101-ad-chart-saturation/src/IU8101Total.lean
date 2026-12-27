import IU8101Saturation

/-! Total Borel maps on the original product. Fill an undefined slot by
the input array itself. This neither loses nor adds any class member. -/
open IU16410 IU823FO IU8111 IU8111DC.LN Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4900

def value (M : Model.{u}) (X Dm C I G : M.obj) (i : N M) (x : M.obj) :=
  pick x fun y => M.mem y (Part M X I) ∧ Entry M Dm C I G i x y

theorem valueV (X Dm C I G : M.obj) {i : Γ → N M} {x : Γ → M.obj}
    (n : Num A i) (v : V A x) :
    V A (fun z => value M X Dm C I G (i z) (x z)) := by
  unfold value
  apply V.pick v
  exact ((V.last _).mem (V.const _)).and (entryD _ _ _ _ n.up v.up (V.last _))

variable {X Dm C R E I G H U x y : M.obj} {n i : N M}

theorem value_at (p : Codes M X Dm C R) (a : M.sub I M.omega)
    (g : Enumeration (Joint M X Dm C R E I) G H)
    (hy : M.mem y (Part M X I)) (w : Entry M Dm C I G i x y) :
    value M X Dm C I G i x = y := by
  unfold value
  apply pick_spec (h:=⟨hy,w⟩)
  rintro z ⟨hz,t⟩
  have eq := g.single i (play (packed M Dm C I x)) (packed M Dm C I z) (packed M Dm C I y) t w
  have e := congrArg (fun r : Real M => unpack M X Dm C I r.v) eq
  exact (unpack_pack p a hz).symm.trans (e.trans (unpack_pack p a hy))

theorem fallback (a : ¬ Hit M X Dm C I G (Part M X I) i x) :
    value M X Dm C I G i x = x := by
  unfold value pick
  split
  · next h => obtain ⟨y,⟨k,t⟩,_⟩ := h; exact (a ⟨y,k,t,k⟩).elim
  · rfl

theorem value_preimage (h : CBER M X Dm C R E) (a : M.sub I (initial M n.v))
    (g : Enumeration (Joint M X Dm C R E I) G H) (i : N M)
    (b : (product M X Dm I).Borel ((product M X Dm I).test U)) :
    Test (product M X Dm I) (fun x => M.mem (value M X Dm C I G i x) U) := by
  have sub : M.sub I M.omega := fun j t => prefix_sub n j (a j t)
  let B := product M X Dm I
  have full : B.Borel (B.test (Part M X I)) :=
    (test_open (C:=B) ((V.root M).mem (V.const (Part M X I)))
      (fun _ _ => ⟨0,fun y _ => y.property⟩)).borel
  have m := slot_test h a g i full
  have k := slot_test h a g i b
  have u := test_of_borel (C:=B) ((V.root M).mem (V.const U)) b
  apply ((m.imp k).and (m.neg.imp u)).congr
  intro z
  by_cases e : Hit M X Dm C I G (Part M X I) i z
  · obtain ⟨y,hy,t,_⟩ := e
    have eq := value_at h.codes sub g hy t
    constructor
    · intro w
      obtain ⟨v,hv,l,s⟩ := w.1 ⟨y,hy,t,hy⟩
      rwa [value_at h.codes sub g hv l]
    · intro w
      rw [eq] at w
      exact ⟨fun _ => ⟨y,hy,t,w⟩,fun f => (f ⟨y,hy,t,hy⟩).elim⟩
  rw [fallback e]
  exact ⟨fun w => w.2 e,fun w => ⟨fun v => (e v).elim,fun _ => w⟩⟩

theorem value_sound (h : CBER M X Dm C R E) (a : M.sub I M.omega)
    (g : Enumeration (Joint M X Dm C R E I) G H) (i : N M) (hx : M.mem x (Part M X I)) :
    M.mem (value M X Dm C I G i x) (Part M X I) ∧
    q M X E I x = q M X E I (value M X Dm C I G i x) := by
  by_cases e : Hit M X Dm C I G (Part M X I) i x
  · obtain ⟨v,hv,t,_⟩ := e
    rw [value_at h.codes a g hv t]
    exact ⟨hv,(graph_coverage h a g hx hv).mpr ⟨i,t⟩⟩
  rw [fallback e]
  exact ⟨hx,rfl⟩

def Enumerates (M : Model.{u}) (X Dm E I F : M.obj) :=
  On M M.omega F ∧
  (∀ i : N M, On M (Part M X I) (read M F i.v) ∧
    ∀ U, (product M X Dm I).Borel ((product M X Dm I).test U) →
      (product M X Dm I).Borel (fun x => M.mem (read M (read M F i.v) x.val) U)) ∧
  ∀ x, M.mem x (Part M X I) → ∀ y, (M.mem y (Part M X I) ∧ q M X E I x = q M X E I y ↔
    ∃ i : N M, read M (read M F i.v) x = y)

theorem total_graphs (ad : AD M) (h : CBER M X Dm C R E) (a : M.sub I (initial M n.v)) :
    ∃ G H F, Enumeration (Joint M X Dm C R E I) G H ∧ Enumerates M X Dm E I F ∧
      ∀ (i : N M) x, M.mem x (Part M X I) →
        read M (read M F i.v) x = value M X Dm C I G i x := by
  have sub : M.sub I M.omega := fun j t => prefix_sub n j (a j t)
  obtain ⟨G,H,g⟩ := finite_graphs ad h n a
  let L (i : N M) := tab M (Part M X I) (value M X Dm C I G i)
  have d : V (base M) (fun z => L (asN M z)) := by
    unfold L tab
    apply V.pick (V.const _)
    apply D.all
    apply D.iff ((V.last _).mem (V.last _).up)
    apply D.ex
    let x := V.last (base M).up.up
    exact (x.mem (V.const _)).and ((V.last _).up.eq
      (x.ord (valueV _ _ _ _ _ (Num.norm (V.root M)).up.up.up x)))
  obtain ⟨F,s⟩ := IU641.FO.seq_exists (x:=L) d
  have e (i : N M) : read M F i.v = L i := IU641.FO.seq_read s i
  have k (i : N M) := tab_spec (Part M X I) (valueV X Dm C I G (Num.const i) (V.root M))
  have w (i : N M) (x) (hx : M.mem x (Part M X I)) :
      read M (read M F i.v) x = value M X Dm C I G i x := by rw [e]; exact (k i).2 x hx
  refine ⟨G,H,F,g,⟨(on_omega M F).mpr ?_,fun i => ⟨?_,?_⟩,?_⟩,w⟩
  · rw [show (fun i : N M => read M F i.v) = L from funext e]
    exact s
  · rw [e]; exact (k i).1
  · intro U b S σ
    obtain ⟨Z,l,t⟩ := (value_preimage h a g i b).borel S σ
    refine ⟨Z,l,fun x => (t x).trans ?_⟩
    exact iff_of_eq (congrArg (fun y => M.mem y U) (w i x.val x.property).symm)
  · intro x hx y
    constructor
    · rintro ⟨hy,qy⟩
      obtain ⟨i,t⟩ := (graph_coverage h sub g hx hy).mp qy
      exact ⟨i,(w i x hx).trans (value_at h.codes sub g hy t)⟩
    · rintro ⟨i,rfl⟩
      rw [w _ _ hx]
      exact value_sound h sub g i hx

theorem least_entry {F : M.obj} (e : Enumerates M X Dm E I F)
    (hx : M.mem x (Part M X I)) (t : Sat M X E I U x) :
    ∃ i : N M, Machine.Smallest (fun j => M.mem (read M (read M F j.v) x) U) i ∧
      M.mem (read M (read M F i.v) x) (Part M X I) ∧
      q M X E I x = q M X E I (read M (read M F i.v) x) := by
  obtain ⟨y,hy,b,k⟩ := t
  obtain ⟨i,w⟩ := (e.2.2 x hx y).mp ⟨hy,b⟩
  obtain ⟨j,d⟩ := Machine.least (P:=fun j => M.mem (read M (read M F j.v) x) U)
    (by fd) ⟨i,by rwa [w]⟩
  exact ⟨j,d,(e.2.2 x hx _).mpr ⟨j,rfl⟩⟩

end IU8101.FO
