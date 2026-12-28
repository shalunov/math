import SharpMarkedNameSeparation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj} {B : V.obj}

def sharpForceCollectSlots : Nat → Nat
  | 0 => 0 | 1 => 4 | 2 => 5 | 3 => 1 | n+4 => n+6

def sharpFNameCollect (f : Formula) : Formula :=
  sharpFEx (sharpFEx (sharpFAnd (.mem 1 3) (sharpFAnd (.mem 0 4)
      (sharpFAnd (sharpBOrdered 2 1 0).compile
        (sharpRename sharpForceCollectSlots (sharpForceSyntax f))))))

theorem sharp_marked_collect_from_ground_stock (M : Presentation O) (g : Generic O S)
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    {U : V.obj} (uc : sharpLiteralConstructible V B U) (s : Nat → V.obj)
    (sc : ∀ n, sharpLiteralConstructible V B (s n)) (f : Formula) :
    ∃ ρ, sharpLiteralConstructible V B ρ ∧ ∀ x : (extension M g).obj,
      (extension M g).mem x (g.name ρ) ↔
      (∃ b, V.mem b U ∧ g.name b = x) ∧
      sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B)
        (push x (g.name ∘ s)) f := by
  obtain ⟨R,rc,rR⟩ := sharp_marked_actual_product uc pc
  let w := push U (push M.carrier (push M.edges s))
  have wc (n : Nat) : sharpLiteralConstructible V B (w n) := by
    rcases n with _|_|_|n
    · exact uc
    · exact pc
    · exact lc
    · exact sc n
  have tr := sharp_literal_constructible_transitive V B
  obtain ⟨ρ,ρc,hρ⟩ := sharp_marked_separation V B R rc (sharpFNameCollect f) w (fun i _ => wc i)
  have core (z b p : V.obj) (zc : sharpLiteralConstructible V B z)
      (bc : sharpLiteralConstructible V B b) (pp : sharpLiteralConstructible V B p) :
      sharpSat V B (push p (push b (push z w)))
        (sharpFAnd (.mem 1 3) (sharpFAnd (.mem 0 4) (sharpFAnd (sharpBOrdered 2 1 0).compile
            (sharpRename sharpForceCollectSlots (sharpForceSyntax f))))) ↔
      V.mem b U ∧ V.mem p M.carrier ∧ z = V.ordered b p ∧ sharpMarkedForces O B (push b s) f p := by
    let e := push p (push b (push z w))
    have ec (n : Nat) : sharpLiteralConstructible V B (e n) := by
      rcases n with _|_|_|n
      · exact pp
      · exact bc
      · exact zc
      · exact wc n
    have order := (sharp_sat_bounded e (sharpBOrdered 2 1 0) ec).trans (sharp_bordered_sat e 2 1 0)
    simp only [sharp_sat_and]
    change (V.mem b U ∧ V.mem p M.carrier ∧ sharpSat V B e (sharpBOrdered 2 1 0).compile ∧
      sharpSat V B e (sharpRename sharpForceCollectSlots (sharpForceSyntax f))) ↔ _
    refine and_congr_right fun _ => and_congr_right fun pv => and_congr order ?_
    have eq : e ∘ sharpForceCollectSlots = sharpForceFrame M p (push b s) := by
      funext n; rcases n with _|_|_|_|n <;> rfl
    exact (sharp_class_rename _ _ _ _ _).trans
      (eq.symm ▸ sharp_sat_force_compile M pc lc f _ (fun n => by
        cases n with | zero => exact bc | succ n => exact sc n) p ((M.valid p).mp pv))
  have read (b p : V.obj) : V.atPair ρ b p ↔ V.mem b U ∧ V.mem p M.carrier ∧
      sharpMarkedForces O B (push b s) f p := by
    change V.mem (V.ordered b p) ρ ↔ _
    rw [hρ]
    constructor
    · rintro ⟨zr,h⟩
      have zc := tr _ _ rc zr
      unfold sharpFNameCollect at h
      simp only [sharp_sat_exist] at h
      obtain ⟨u,cu,q,cq,k⟩ := h
      obtain ⟨bu,pp,eq,fq⟩ := (core _ u q zc cu cq).mp k
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact ⟨bu,pp,fq⟩
    · rintro ⟨bu,pp,fp⟩
      have bc := tr _ _ uc bu
      have pC := tr _ _ pc pp
      refine ⟨(rR _).mpr ⟨b,p,bu,pp,rfl⟩,?_⟩
      unfold sharpFNameCollect
      simp only [sharp_sat_exist]
      exact ⟨b,bc,p,pC,(core _ b p (sharp_marked_ordered bc pC) bc pC).mpr ⟨bu,pp,rfl,fp⟩⟩
  refine ⟨ρ,ρc,fun x => (g.members (show g.Domain from x) ρ).trans ?_⟩
  have eq (b : V.obj) : g.name ∘ push b s = (push (g.name b) (g.name ∘ s) : Nat → (extension M g).obj) := by
    funext i; cases i <;> rfl
  have truth (b : V.obj) (bc : sharpLiteralConstructible V B b) :
      sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B) (push (g.name b) (g.name ∘ s)) f ↔
        Seen S (sharpMarkedForces O B (push b s) f) :=
    eq b ▸ sharp_marked_actual_ordinary_truth M g pc lc f _ (fun n => by
      cases n with | zero => exact bc | succ n => exact sc n)
  constructor
  · rintro ⟨b,p,pg,e,rfl⟩
    obtain ⟨bu,_,fp⟩ := (read b p).mp e
    exact ⟨⟨b,bu,rfl⟩,(truth b (tr _ _ uc bu)).mpr ⟨p,pg,fp⟩⟩
  · rintro ⟨⟨b,bu,rfl⟩,h⟩
    obtain ⟨p,pg,fp⟩ := (truth b (tr _ _ uc bu)).mp h
    exact ⟨b,p,pg,(read b p).mpr ⟨bu,(M.valid p).mpr (g.valid p pg),fp⟩,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
