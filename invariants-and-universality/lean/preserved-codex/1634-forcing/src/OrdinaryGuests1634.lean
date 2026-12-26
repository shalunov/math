import OrdinarySquare1634

/-! Ordinary reading of the named hosts. The two-valued statements
include arbitrary functions, with no restriction to definable, Borel
or ground-model guests. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Finish
open Cardinal EastonBV Borel FaceRead InvariantsUniversality.KunenBorel
open IU.Model1636 IU.Model1636.Steps IU.Root.Ch17.JointGroups

theorem graph_ordinary (F : Borel.Decoder Prop) :
    HostAt ⊤ (axisOne Prop) (encode (both F)) ↔ ReceivesAll (interpret F) := by
  rw [← ordinary_square]
  refine ⟨fun h => ?_, fun h => square_host (square_max h)⟩
  have he : asDecoder (encode (both F)) = F := by
    funext x y
    apply (stream_eq _ _).mp
    have hv := read_edge h.1 (le_refl (⊤ : Prop)) (present (both F) ![x,y])
    exact hv trivial
  rw [← he]
  exact top_unique (square_reflect h)

def fourCantor (D : MapN Prop 4) (x : Fin 4 → Cantor) : Cantor :=
  cantor (D (bitsOf ∘ x))

theorem ordinary_four {D : MapN Prop 4} (hd : universal4 D)
    (T : (Fin 4 → Cantor) → Cantor) :
    ∃ f : Fin 4 → (Fin 3 → Cantor) → Cantor, ∀ x : Fin 4 → Cantor,
      fourCantor D ![f 0 ![x 1,x 2,x 3], f 1 ![x 0,x 2,x 3],
        f 2 ![x 0,x 1,x 3], f 3 ![x 0,x 1,x 2]] = T x := by
  let A : MapN Prop 4 := fun z => bitsOf (T (cantor ∘ z))
  have ha : Local ⊤ A := by
    intro x y b _ he hb
    have e : x = y := funext fun i => (stream_eq _ _).mp (he i hb)
    exact (stream_eq _ _).mpr (congrArg A e)
  obtain ⟨L,_,hl⟩ := hd.2 A ⊤ ha
  let f (i : Fin 4) (y : Fin 3 → Cantor) := cantor (L i (bitsOf ∘ y))
  refine ⟨f,fun x => ?_⟩
  have eq := (stream_eq _ _).mp (hl (bitsOf ∘ x) trivial)
  have e : cantor ∘ (bitsOf ∘ x) = x := funext fun i => cantor_bits (x i)
  have he : bitsOf ∘ ![f 0 ![x 1,x 2,x 3], f 1 ![x 0,x 2,x 3],
      f 2 ![x 0,x 1,x 3], f 3 ![x 0,x 1,x 2]] =
      (fun i : Fin 4 => L i (i.removeNth (bitsOf ∘ x))) := by
    rw [four_tuples]
    have aux (i : Fin 4) (a b c : Cantor) :
        bitsOf (f i ![a,b,c]) = L i ![bitsOf a,bitsOf b,bitsOf c] := by
      unfold f
      rw [bits_cantor]
      apply congrArg (L i)
      funext k
      fin_cases k <;> rfl
    funext i
    fin_cases i
    · exact aux 0 (x 1) (x 2) (x 3)
    · exact aux 1 (x 0) (x 2) (x 3)
    · exact aux 2 (x 0) (x 1) (x 3)
    · exact aux 3 (x 0) (x 1) (x 2)
  rw [fourCantor,he,eq]
  unfold A
  rw [e,cantor_bits]

/-- A separate two-valued application of the provider's actual fields.
The Cantor decoder here is specifically the interpretation of W. -/
theorem ordinary_model {L : IntervalLadderSystem lam nu} {W : Name Prop}
    (h : ModelData Prop L W) :
    Coexistence ∧ ReceivesAll (interpret (realizedDecoder W)) ∧
      ∀ n, ClosedUnion {z : Cantor × Cantor | interpret (realizedDecoder W) z n = true} := by
  have hc := power_of_continuum uncountable_lam.le h.continuum
  obtain ⟨ht,hd⟩ := square_from_binary hc h.test.2.1 h.test.2.2.1
  exact ⟨ordinary_hosts h,(ordinary_square _).mp (square_truth hd),ordinary_bits ht⟩

end IU1634.Finish
