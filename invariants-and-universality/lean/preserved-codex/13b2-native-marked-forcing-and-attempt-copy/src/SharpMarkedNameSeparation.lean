import SharpMarkedTypeTransfer
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj} {B : V.obj}

def sharpForceNameCutSlots : Nat → Nat
  | 0 => 0 | 1 => 5 | 2 => 6 | 3 => 1 | n+4 => n+7

def sharpFNameCut (f : Formula) : Formula :=
  sharpFEx (sharpFEx
    (sharpFAnd (.mem 1 4) (sharpFAnd (.mem 0 5)
      (sharpFAnd (sharpBOrdered 2 1 0).compile
        (sharpFAnd (sharpBNameEntry 5 6 0 1 3).compile
          (sharpRename sharpForceNameCutSlots (sharpForceSyntax f)))))))

theorem sharp_marked_actual_separation_name (M : Presentation O)
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    {τ : V.obj} (tc : sharpLiteralConstructible V B τ) (s : Nat → V.obj)
    (sc : ∀ n, sharpLiteralConstructible V B (s n)) (f : Formula) :
    ∃ ρ, sharpLiteralConstructible V B ρ ∧
      (∀ z, V.mem z ρ → ∃ b p, z = V.ordered b p) ∧
      ∀ b p, V.atPair ρ b p ↔
      IU11121.Forcing.Entry O p b τ ∧ sharpMarkedForces O B (push b s) f p := by
  obtain ⟨a,U,oa,hu,tu,_⟩ := sharp_marked_two_members tc tc
  have ut := sharp_marked_stage_transitive oa hu
  have uc := sharp_marked_stage_is_member oa hu
  have stock := sharp_name_stock_of_transitive (O := O) ut
  obtain ⟨R,rc,rR⟩ := sharp_marked_actual_product uc pc
  let w := push τ (push U (push M.carrier (push M.edges s)))
  have wc (n : Nat) : sharpLiteralConstructible V B (w n) := by
    rcases n with _|_|_|_|n
    · exact tc
    · exact uc
    · exact pc
    · exact lc
    · exact sc n
  have tr := sharp_literal_constructible_transitive V B
  obtain ⟨ρ,ρc,hρ⟩ := sharp_marked_separation V B R rc (sharpFNameCut f) w (fun i _ => wc i)
  have core (z b p : V.obj) (zc : sharpLiteralConstructible V B z)
      (bc : sharpLiteralConstructible V B b) (pp : sharpLiteralConstructible V B p) :
      sharpSat V B (push p (push b (push z w)))
        (sharpFAnd (.mem 1 4) (sharpFAnd (.mem 0 5) (sharpFAnd (sharpBOrdered 2 1 0).compile
          (sharpFAnd (sharpBNameEntry 5 6 0 1 3).compile
            (sharpRename sharpForceNameCutSlots (sharpForceSyntax f)))))) ↔
      V.mem b U ∧ V.mem p M.carrier ∧ z = V.ordered b p ∧
        IU11121.Forcing.Entry O p b τ ∧ sharpMarkedForces O B (push b s) f p := by
    let e := push p (push b (push z w))
    have ec (n : Nat) : sharpLiteralConstructible V B (e n) := by
      rcases n with _|_|_|n
      · exact pp
      · exact bc
      · exact zc
      · exact wc n
    have en := (sharp_sat_bounded e (sharpBNameEntry 5 6 0 1 3) ec).trans
      (sharp_bname_entry_sat M e 5 6 0 1 3 rfl rfl)
    have order := (sharp_sat_bounded e (sharpBOrdered 2 1 0) ec).trans (sharp_bordered_sat e 2 1 0)
    simp only [sharp_sat_and]
    change (V.mem b U ∧ V.mem p M.carrier ∧ sharpSat V B e (sharpBOrdered 2 1 0).compile ∧
      sharpSat V B e (sharpBNameEntry 5 6 0 1 3).compile ∧
      sharpSat V B e (sharpRename sharpForceNameCutSlots (sharpForceSyntax f))) ↔ _
    refine and_congr_right fun _ => and_congr_right fun pv =>
      and_congr order (and_congr en ?_)
    have eq : e ∘ sharpForceNameCutSlots = sharpForceFrame M p (push b s) := by
      funext n; rcases n with _|_|_|_|n <;> rfl
    exact (sharp_class_rename _ _ _ _ _).trans
      (eq.symm ▸ sharp_sat_force_compile M pc lc f _ (fun n => by
        cases n with | zero => exact bc | succ n => exact sc n) p ((M.valid p).mp pv))
  refine ⟨ρ,ρc,fun z h => ?_,fun b p => ?_⟩
  · obtain ⟨b,p,_,_,e⟩ := (rR z).mp ((hρ z).mp h).1
    exact ⟨b,p,e⟩
  · change V.mem (V.ordered b p) ρ ↔ _
    rw [hρ]
    constructor
    · rintro ⟨zr,h⟩
      have zc := tr _ _ rc zr
      unfold sharpFNameCut at h
      simp only [sharp_sat_exist] at h
      obtain ⟨u,cu,q,cq,k⟩ := h
      obtain ⟨_,_,eq,e,fq⟩ := (core _ u q zc cu cq).mp k
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact ⟨e,fq⟩
    · rintro ⟨e,fp⟩
      have bu := stock p b τ tu e
      have e' := e
      obtain ⟨q,pq,_⟩ := e'
      have pp := (M.valid p).mpr pq.1
      have bc := tr _ _ uc bu
      have pC := tr _ _ pc pp
      refine ⟨(rR _).mpr ⟨b,p,bu,pp,rfl⟩,?_⟩
      unfold sharpFNameCut
      simp only [sharp_sat_exist]
      exact ⟨b,bc,p,pC,(core _ b p (sharp_marked_ordered bc pC) bc pC).mpr ⟨bu,pp,rfl,e,fp⟩⟩

theorem sharp_marked_original_name_image_separation (M : Presentation O) (g : Generic O S)
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    {τ : V.obj} (tc : sharpLiteralConstructible V B τ) (s : Nat → V.obj)
    (sc : ∀ n, sharpLiteralConstructible V B (s n)) (f : Formula) :
    ∃ ρ, sharpLiteralConstructible V B ρ ∧ ∀ x : (extension M g).obj,
      (extension M g).mem x (g.name ρ) ↔ (extension M g).mem x (g.name τ) ∧
        sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B)
          (push x (g.name ∘ s)) f := by
  obtain ⟨ρ,ρc,_,hρ⟩ := sharp_marked_actual_separation_name M pc lc tc s sc f
  refine ⟨ρ,ρc,?_⟩
  intro x
  change g.mem x (g.name ρ) ↔ g.mem x (g.name τ) ∧ _
  refine (g.members (show g.Domain from x) ρ).trans (Iff.trans ?_ (and_congr_left fun _ => (g.members (show g.Domain from x) τ).symm))
  have eq (b : V.obj) : g.name ∘ push b s = (push (g.name b) (g.name ∘ s) : Nat → (extension M g).obj) := by
    funext i; cases i <;> rfl
  have truth (b : V.obj) (bc : sharpLiteralConstructible V B b) :
      sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B) (push (g.name b) (g.name ∘ s)) f ↔
        Seen S (sharpMarkedForces O B (push b s) f) :=
    eq b ▸ sharp_marked_actual_ordinary_truth M g pc lc f _ (fun n => by
      cases n with | zero => exact bc | succ n => exact sc n)
  constructor
  · rintro ⟨b,p,pg,h,rfl⟩
    obtain ⟨e,fp⟩ := (hρ b p).mp h
    have bc := (sharp_marked_entry_witness tc e).1
    obtain ⟨q,pq,t⟩ := e
    exact ⟨⟨b,q,g.weaker p pg q pq,t,rfl⟩,(truth b bc).mpr ⟨p,pg,fp⟩⟩
  · rintro ⟨⟨b,p,pg,e,rfl⟩,h⟩
    have bc := (sharp_marked_atPair_fields tc e).1
    obtain ⟨q,qg,fq⟩ := (truth b bc).mp h
    obtain ⟨r,rg,rp,rq⟩ := g.directed p pg q qg
    exact ⟨b,r,rg,(hρ b r).mpr ⟨⟨p,rp,e⟩,sharpMarkedForces_mono fq rq⟩,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
