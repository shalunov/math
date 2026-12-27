import IU222Dispatch
import S223Capture

open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4800

open IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
variable {G : M.obj} {x C E : Real M} {n : N M} {P : Real M → Prop}

theorem recordD {r : Γ → Real M} {i t : Γ → N M} (G : M.obj)
    (a : RV A r) (l : Num A i) (b : Num A t) :
    RV A (fun z => record (value G (r z)) (i z) (t z)) :=
  (repD G a l).join (tagD b)

theorem maskFailureD (G : M.obj) (x : Real M) (n : N M) :
    BinaryD M (fun b r => MaskFailure G x b n r) := by
  intro Γ A b r c a
  apply D.allN
  let i := Num.norm (V.last A)
  apply D.imp (i.lt (Num.const _))
  apply D.allN; apply D.allN; apply D.allN
  let t := (Num.norm (V.last A.up)).up.up
  let u := (Num.norm (V.last A.up.up)).up
  let j := Num.norm (V.last A.up.up.up)
  let s := addD a c
  let z := mateD G n a.up s.up i
  exact (recognizesD ((recordD G a.up.up.up.up i.up.up.up t).join
    (recordD G s.up.up.up.up z.up.up.up u)) (RV.const x) j).neg

/-- Every computable mask, every label and every dyadic threshold on
one actual event. P may be any particular definable restriction. -/
def Residue (P : Real M → Prop) (G : M.obj) (x E : Real M) (n : N M) (r : Real M) :=
  ¬AllOpen E r ∧ (∀ k, Wins P G E n k r) ∧
    ∀ b, TLe b x → MaskFailure G x b n r

theorem residueD (p : Region M P) (G : M.obj) (x E : Real M) (n : N M) :
    Region M (Residue P G x E n) := by
  intro Γ A r a
  apply D.and (allOpenD (RV.const _) a).neg
  apply D.and
  · apply D.allN
    exact winsD p G E n (Num.norm (V.last _)) a.up
  apply allR
  let b := RV.view (V.last A)
  exact (D.TLe b (RV.const _)).imp (maskFailureD G x n b a.up)

theorem residue_ae (ad : AD M) (o : Obstruction x n G C E) (p : Region M P) :
    AE M (Residue P G x E n) := by
  have h := all_below ad x (Q:=fun b r => MaskFailure G x b n r)
    (maskFailureD G x n) (fun _ t => (mask_failure ad o t).imp (fun _ a => a.2))
  apply ((outside_small ad o.small).both ((unbounded_gain ad o p).both h)).imp
  exact fun _ v => ⟨v.1,fun k a y b i j => v.2.1 a y b i j k,v.2.2⟩

theorem coded_core (ad : AD M) (o : Obstruction x n G C E) (p : Region M P) :
    Region M (Orbit x (Residue P G x E n)) ∧ ConullOn (Orbit x (Residue P G x E n)) := by
  have t := invariant_core ad x (residueD p G x E n) (residue_ae ad o p)
  exact ⟨t.1,t.2.1⟩

/-- A single pure first-order formula for the event on this carrier. -/
theorem core_formula (p : Region M P) (G : M.obj) (x E : Real M) (n : N M) :
    ∃ (φ : Formula) (s : Nat → M.obj), ∀ r : Real M,
      φ.holds M.mem (push r.v s) ↔ Orbit x (Residue P G x E n) r := by
  obtain ⟨φ,s,h⟩ := D.formula (orbitD x (residueD p G x E n) (RV.view (V.root M)))
  exact ⟨φ,s,fun r => by simpa only [view_eq] using h r.v⟩

theorem orbit_edge {r b : Real M} {f g : Fn M}
    (h : Orbit x (Residue P G x E n) r) (a : Computes (bit x) f)
    (d : Computes (bit x) g) (l : ∀ i, g (f i) = i) (u : ∀ i, f (g i) = i)
    (m : TLe b x) :
    Edge x E r (Action f b r) ∧ Orbit x (Residue P G x E n) (Action f b r) := by
  have t := orbit_preserved h a (fun i j e =>
    (l i).symm.trans ((congrArg g e).trans (l j))) m
  exact ⟨⟨(orbit_self h).1,(orbit_self t).1,action_degree a d u m r⟩,t⟩

/-- On the same coded core, mask by the entire fixed real. This is a
restriction on the very oracle used by the finite readout argument. -/
theorem payload_edge {r : Real M} (h : Orbit x (Residue P G x E n) r) :
    Edge x E r (addBits r (payload x)) ∧
    Orbit x (Residue P G x E n) (addBits r (payload x)) ∧
    MaskFailure G x (payload x) n r := by
  have a := Computes.ident (o:=bit x)
  have t := orbit_edge h a a (fun _ => rfl) (fun _ => rfl) (payload_le x)
  have q : Reindex (fun i => i) r = r := Real.by_bit fun _ => reindex_bit a.1 r _
  unfold Action at t
  rw [q] at t
  exact ⟨t.1,t.2,(orbit_self h).2.2 _ (payload_le x)⟩

/-- A positive part cannot have a bounded-density joint law, even with
the larger marginal obtained by forgetting the label. -/
theorem no_bounded_piece (ad : AD M) (o : Obstruction x n G C E) (p : Region M P)
    (pos : ¬Vanishes P) (k : N M) :
    ∃ r, Orbit x (Residue P G x E n) r ∧ P r ∧
      ∀ i, i < n → Gain P (Seen G E n) k r (rep G r i) := by
  obtain ⟨U,u,v⟩ := (coded_core ad o p).2
  have a : ∃ r, P r ∧ ¬AllOpen U r := by
    apply byContradiction
    intro no
    exact pos fun m => ⟨U,u m,fun r z => (not_not.mp (fun f => no ⟨r,z,f⟩) : AllOpen U r) m⟩
  obtain ⟨r,h,b⟩ := a
  have z := v r b
  have l := orbit_self z
  exact ⟨r,z,h,l.2.1 k h _ (good_value o.borel l.1)⟩

/-- Remaining alternative, with the original input to the receiver
and its full conclusions left intact on the successful branch. -/
theorem support_or_residue (M : Model.{u}) (ad : AD M) :
    (FiniteSlices M ∧ Unordered M ∧ Singleton M) ∨
    ∃ (x : Real M) (n : N M) (G : M.obj) (C E : Real M), Obstruction x n G C E ∧
      (∀ k, ∃ m, ∀ w, Level m w → Thin (Seen G E n w) k) ∧
      ∀ P, Region M P → ConullOn (Orbit x (Residue P G x E n)) := by
  rcases finite_slices_or_obstruction M ad with s|⟨x,n,G,C,E,o⟩
  · have a := fair_facts_of_ad M ad
    have l : ∀ I, CountableIn M I → CaptureFor M I :=
      fun _ t => IU223FO.Lists.capture_of_ad ad t
    exact .inl ⟨s,unordered_conditional M a s l,singleton_conditional M a s l⟩
  exact .inr ⟨x,n,G,C,E,o,uniform_diffusion ad o,fun _ p => (coded_core ad o p).2⟩

end IU222FO.Decode
