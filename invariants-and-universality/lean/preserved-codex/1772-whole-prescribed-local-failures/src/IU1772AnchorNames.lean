import IU1772AnchorSelections
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Anchor
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
set_option maxRecDepth 5000 in
theorem selection_table (B : GroundZF M) (hO : O ∈ M) (o : Digits O)
    (hC : C ∈ M) (hn : n ∈ M) (ht : t ∈ M) (hχ : χ ∈ M) (hV : V ∈ M) (hJ : J ∈ M) (hs : s ∈ M)
    (em : e ∈ M) (am : A ∈ M) (U T D : Code P) :
    ∃ R ∈ M, ∃ Y ∈ M, ∀ j ∈ e, ∀ X ∈ A, ∃ N : Code P,
      N.raw = fiber R Y (pair j X) ∧ N.raw ⊆ R ∧
      ∀ G : Set P.Conditions, Generic P G → ∀ z,
        z ∈ N.get G ↔ z ∈ U.get G ∧ InBest (extension P G) O C n t (U.get G)
          X (T.get G) j χ V (D.get G) J s z := by
  let v : Vector.{u} := fun i x => (push (checkName P O) (push (checkName P C) (push (checkName P n) (push (checkName P t) (push U.raw (push x (push T.raw (push i (push (checkName P χ) (push (checkName P V) (push D.raw (push (checkName P J) (push (checkName P s) (numbers B P))))))))))))))
  have tm : Template M v := by
    have m := B.basic.checkFragment P
    intro i
    rcases i with _|i
    · exact .inr (.inr ⟨_,checkName_mem P m hO,fun _ _ => rfl⟩)
    rcases i with _|i
    · exact .inr (.inr ⟨_,checkName_mem P m hC,fun _ _ => rfl⟩)
    rcases i with _|i
    · exact .inr (.inr ⟨_,checkName_mem P m hn,fun _ _ => rfl⟩)
    rcases i with _|i
    · exact .inr (.inr ⟨_,checkName_mem P m ht,fun _ _ => rfl⟩)
    rcases i with _|i
    · exact .inr (.inr ⟨_,U.inside,fun _ _ => rfl⟩)
    rcases i with _|i
    · exact .inr (.inl (fun _ _ => rfl))
    rcases i with _|i
    · exact .inr (.inr ⟨_,T.inside,fun _ _ => rfl⟩)
    rcases i with _|i
    · exact .inl (fun _ _ => rfl)
    rcases i with _|i
    · exact .inr (.inr ⟨_,checkName_mem P m hχ,fun _ _ => rfl⟩)
    rcases i with _|i
    · exact .inr (.inr ⟨_,checkName_mem P m hV,fun _ _ => rfl⟩)
    rcases i with _|i
    · exact .inr (.inr ⟨_,D.inside,fun _ _ => rfl⟩)
    rcases i with _|i
    · exact .inr (.inr ⟨_,checkName_mem P m hJ,fun _ _ => rfl⟩)
    rcases i with _|i
    · exact .inr (.inr ⟨_,checkName_mem P m hs,fun _ _ => rfl⟩)
    exact .inr (.inr ⟨_,(numbers_names B P hO o i).1,fun _ _ => rfl⟩)
  have nm (j) (je : j ∈ e) (X) (k : X ∈ A) :
      Names P (v (checkName P j) (checkName P X)) := by
    have hj := P.down em je
    have hX := P.down am k
    exact (pushes (Code.old B P hO) (pushes (Code.old B P hC) (pushes (Code.old B P hn) (pushes (Code.old B P ht) (pushes U (pushes (Code.old B P hX) (pushes T (pushes (Code.old B P hj) (pushes (Code.old B P hχ) (pushes (Code.old B P hV) (pushes D (pushes (Code.old B P hJ) (pushes (Code.old B P hs) (numbers_names B P hO o))))))))))))))
  obtain ⟨R,rm,Y,ym,b⟩ := forced_fibers B tm (bestCode (ground_space P B) hO o) em am U nm
  refine ⟨R,rm,Y,ym,?_⟩
  intro j je X k
  have hj := P.down em je
  have hX := P.down am k
  obtain ⟨N,q,l,r⟩ := b j je X k
  refine ⟨N,q,l,?_⟩
  intro G g z
  let w := (pushName (Code.old B P hO) (pushName (Code.old B P hC) (pushName (Code.old B P hn) (pushName (Code.old B P ht) (pushName U (pushName (Code.old B P hX) (pushName T (pushName (Code.old B P hj) (pushName (Code.old B P hχ) (pushName (Code.old B P hV) (pushName D (pushName (Code.old B P hJ) (pushName (Code.old B P hs) (numbers B P))))))))))))))
  have p := nm j je X k
  have m : Params (extension P G) (readArgs P G w) :=
    fun i => (mem_extension P G _).mpr ⟨_,(p i).1,(p i).2,rfl⟩
  have eq : readArgs P G w = inputs O C n t (U.get G) X (T.get G) j χ V (D.get G) J s := by
    simp only [w,args_push,Code.old_get B _ g,numbers_read B g]
    rfl
  have l' := r G g z
  change z ∈ N.get G ↔ z ∈ U.get G ∧ Holds _ (push z (readArgs P G w)) _ at l'
  rw [eq] at l' m
  exact l'.trans (and_congr_right fun k => selection_spec (ground_space P B) hO o
    (generic_space B g) m ((generic_space B g).down (U.mem G) k))

end MixedBV.Ground.Relative.Native.Signed.Fusion.Anchor
end
