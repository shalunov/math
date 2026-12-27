import IU222DigitDifference
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {G : M.obj} {x r s C E : Real M} {n i j : N M}
variable {T U V : N M → Real M → N M}

/-- The three numerical slots are separate from the digit prefix.
No invariance or component theorem is assumed of these functions. -/
def slots (T U V : N M → Real M → N M) (i : N M) (r : Real M) :=
  cp (T i r) (cp (U i r) (V i r))

theorem slotsD (t : Indices M T) (u : Indices M U) (v : Indices M V) :
    Indices M (slots T U V) := fun i r => (t i r).cp ((u i r).cp (v i r))

theorem slots_bound {a b c : N M} (t : T i r < a) (u : U i r < b) (v : V i r < c) :
    slots T U V i r < cp a (cp b c) :=
  cp_lt (llt (monoL _ (.inr t)) (strictR _ (cp_lt (llt (monoL _ (.inr u)) (strictR _ v)))))

def liftLabel (G : M.obj) (n a i : N M) (r : Real M) := mate G n r (act a r) i

theorem liftD (G : M.obj) (n : N M) {a i : Γ → N M} {r : Γ → Real M}
    (t : Num A a) (u : Num A i) (v : RV A r) :
    Num A (fun z => liftLabel G n (a z) (i z) (r z)) :=
  mateD G n v (acts t v) u

theorem label_bijection (o : Obstruction x n G C E) (h : Safe E r) (a : N M) :
    (∀ i, i < n → liftLabel G n a i r < n ∧
      degree (rep G r i) = degree (rep G (act a r) (liftLabel G n a i r))) ∧
    ∃ b, (∀ s, act b (act a s) = s) ∧ (∀ s, act a (act b s) = s) ∧
      (∀ i, i < n → liftLabel G n b (liftLabel G n a i r) (act a r) = i) ∧
      ∀ j, j < n → liftLabel G n b j (act a r) < n ∧
        liftLabel G n a (liftLabel G n b j (act a r)) r = j := by
  obtain ⟨b,l,v⟩ := act_reverse a
  have t := (safe_edge x h a).1
  refine ⟨fun i e => matching o t e,b,l,v,fun i e => ?_,fun j e => ?_⟩
  · unfold liftLabel; rw [l]; exact inverse_match o t e
  unfold liftLabel; rw [l]
  exact ⟨(matching o t.rev e).1,inverse_match o t.rev e⟩

theorem lift_inj (o : Obstruction x n G C E) (h : Safe E r) (a : N M)
    (v : i < n) (w : j < n) (e : liftLabel G n a i r = liftLabel G n a j r) :
    i = j := by
  obtain ⟨b,_,_,l,_⟩ := (label_bijection o h a).2
  exact (l _ v).symm.trans ((congrArg (fun i => liftLabel G n b i (act a r)) e).trans (l _ w))

def shifted (G : M.obj) (n a : N M) (T : N M → Real M → N M)
    (i : N M) (r : Real M) := received G T (liftLabel G n a i r) (act a r)

theorem shiftedD (G : M.obj) (n a : N M) (t : Indices M T) :
    Signals M (shifted G n a T) :=
  fun i r => receivedD G t (liftD G n (Num.const _) i r) (acts (Num.const _) r)

theorem obs_degree (G : M.obj) (T : N M → Real M → N M) (i : N M) (r : Real M) :
    degree (received G T i r) = degree (rep G r i) :=
  (degree_eq _ _).mpr ⟨join_le (TLe.refl _) (tag_le _ _),join_l _ _⟩

theorem obs_recovers (o : Obstruction x n G C E) (h : Safe E r)
    (v : i < n) (w : j < n) (e : received G T i r = received G T j r) : i = j :=
  o.distinct _ _ (good_value o.borel (clear_good acts h)) _ _ v w
    (congrArg degree (record_eq e).1)

theorem shifted_recovers (o : Obstruction x n G C E) (h : Safe E r) {a : N M}
    (v : i < n) (w : j < n) (e : shifted G n a T i r = shifted G n a T j r) : i = j := by
  have y := (label_bijection o h a).1
  exact lift_inj o h a v w (obs_recovers o (clear_step acts h a) (y _ v).1 (y _ w).1 e)

theorem obs_equivalent (o : Obstruction x n G C E) (h : Safe E r)
    (a : N M) (v : i < n) (T : N M → Real M → N M) :
    degree (received G T i r) = degree (shifted G n a T i r) := by
  rw [shifted,obs_degree,obs_degree]
  exact ((label_bijection o h a).1 _ v).2

def leastRead (r s : Real M) := minim (Tagged 0 r s)

theorem leastReadD {r s : Γ → Real M} (u : RV A r) (v : RV A s) :
    Num A (fun z => leastRead (r z) (s z)) :=
  minD (P:=fun z => Tagged 0 (r z) (s z))
    (taggedD (Num.const _) (Num.norm (V.last _)) u.up v.up)

theorem leastRead_spec (v : TLe s r) : Smallest (Tagged 0 r s) (leastRead r s) := by
  obtain ⟨c,h⟩ := (tLe_iff_certificates r s).mp v
  exact min_spec (fun i => taggedD (Num.const _) i (RV.const _) (RV.const _))
    ⟨cp 0 c,by simpa only [Tagged,lo_cp,hi_cp,true_and]⟩

def Recode (H L : M.obj) (r s : Real M) :=
  Smallest (Tagged 0 r s) (leastRead r s) ∧ ∃ u, Rel H (join r s) u ∧
    (∀ i, bit u i = 1 ↔ i = leastRead r s) ∧ Rel L (join r u) s

theorem recoders (M : Model.{u}) :
    ∃ B D : Real M, ∃ H L : M.obj, Borel H B ∧ Borel L D ∧
      ∀ r s, TLe s r → Recode H L r s := by
  obtain ⟨B,D,H,L,h,l,u,g⟩ := borel_recode_and_recover (0 : N M)
  refine ⟨B,D,H,L,h,l,fun r s e => ?_⟩
  obtain ⟨v,w⟩ := h.2.1 (join r s)
  have p := leastRead_spec e
  exact ⟨p,v,w,fun i => ((u _ _ _).mp w i).trans
    ⟨fun a => a.eq p,fun a => a ▸ p⟩,(g _ _ _ w e).1⟩

theorem same_cell {a b c : Real M} (v : TLe b a) (w : TLe c a) :
    leastRead a b = leastRead a c ↔ b = c := by
  refine ⟨fun e => ?_,fun e => e ▸ rfl⟩
  have h := leastRead_spec v
  rw [e] at h
  exact (recover_tagged_observation h (leastRead_spec w)).2

end IU222FO.Decode
