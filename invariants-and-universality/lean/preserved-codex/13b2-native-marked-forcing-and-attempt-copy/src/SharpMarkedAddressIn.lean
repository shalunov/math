import SharpMarkedAddressFormula
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.Cross
variable {V : ZFCModel.{0}} {Par : V.obj}

private theorem address_no_self (x : V.obj) (xx : V.mem x x) : False := by
  have xin : V.mem x (V.singleton x) := (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  obtain ⟨y,yin,least⟩ := V.laws.foundation (V.singleton x) (nonempty_set xin)
  have eq := ((V.laws.pair_spec _ _ _).mp yin).elim id id
  subst y
  exact least x xx xin

private theorem ord_limit_succ {k i : V.obj} (ok : V.Ordinal k)
    (lim : ¬∃ j, V.mem j k ∧ k = V.succ j) (ik : V.mem i k) :
    V.mem (V.succ i) k := by
  rcases sharp_ordinal_trichotomy (sharp_succ_ordinal (ord_mem ok ik)) ok with eq|lt|gt
  · exact (lim ⟨i,ik,eq.symm⟩).elim
  · exact lt
  · rcases (V.mem_succ _ _).mp gt with ki|e
    · exact (address_no_self _ (ok.1 _ ik _ ki)).elim
    · exact (address_no_self _ (e ▸ ik)).elim

theorem sharp_marked_address_inverse_in {α X R β f G : V.obj} (tape : Tape V α X R β f)
    (orig : sharpAddressPrefix V X R β G) : sharpLiteralConstructible V Par G := by
  have ⟨xc,rc⟩ := sharp_marked_square_order (Par := Par) tape.square
  let C := sharpLiteralConstructible V Par
  let tr := sharp_literal_constructible_transitive V Par
  obtain ⟨p,compat⟩ := sharp_true_packed_marked_step V Par
  have same : sharpPackedMarkedStepBase V p = sharpMarkedDefBase V Par :=
    funext fun x => funext fun y => propext (compat x y)
  have ce : sharpPackedConstructible V p = C := by
    funext x
    apply propext
    unfold sharpPackedConstructible C sharpLiteralConstructible
    rw [same]
  let BadAt (n : V.obj) := ∃ F, V.Map F n X ∧ sharpAssignmentAgree V n G F ∧ ¬ C F
  obtain ⟨D,rD⟩ := V.cut (V.succ β) (push X (push G (V.env p)))
    (fun s => ∃ F, V.Map F (s 0) (s 1) ∧ sharpAssignmentAgree V (s 0) (s 2) F ∧
      ¬ sharpPackedConstructible V (s 3) F)
    (D.some ((D.graph V 0 1 2).both ((sharp_assignment_agree_def V 1 3 0).both
      (sharp_packed_constructible_definable V 4 0).neg)))
  change ∀ n, V.mem n D ↔ V.mem n (V.succ β) ∧
    ∃ F, V.Map F n X ∧ sharpAssignmentAgree V n G F ∧ ¬ sharpPackedConstructible V p F at rD
  rw [ce] at rD
  change ∀ n, V.mem n D ↔ V.mem n (V.succ β) ∧ BadAt n at rD
  by_contra bad
  have badβ := (rD β).mpr ⟨(V.mem_succ _ _).mpr (.inr rfl),G,orig.1,fun _ _ _ => Iff.rfl,bad⟩
  obtain ⟨k,kD,min⟩ := V.laws.foundation D (nonempty_set badβ)
  obtain ⟨kb,F,fm,ag,badF⟩ := (rD _).mp kD
  have os := sharp_succ_ordinal tape.ord
  have ok := ord_mem os kb
  have kβ : V.sub k β := by
    intro i hi
    rcases (V.mem_succ _ _).mp kb with h|rfl
    · exact tape.ord.1 _ h _ hi
    · exact hi
  have haveF (n : V.obj) (nk : V.mem n k) (A : V.obj) (aM : V.Map A n X)
      (nA : sharpAssignmentAgree V n G A) : C A :=
    Classical.byContradiction fun no => min _ nk ((rD _).mpr ⟨os.1 _ kb _ nk,A,aM,nA,no⟩)
  have earlier (n : V.obj) (nk : V.mem n k) :
      ∃ A, C A ∧ sharpAddressPrefix V X R n A ∧ sharpAssignmentAgree V n G A := by
    have sn : V.sub n β := fun x xn => kβ _ (ok.1 _ nk _ xn)
    obtain ⟨A,aM,nA⟩ := sharp_address_inverse_restriction orig (ord_mem ok nk) sn
    exact ⟨A,haveF n nk A aM.1 nA,aM,nA⟩
  apply badF
  by_cases su : ∃ n, V.mem n k ∧ k = V.succ n
  · obtain ⟨n,nk,rfl⟩ := su
    obtain ⟨A,ac,aM,nA⟩ := earlier n nk
    have yX := (fm.2 _ nk).1
    let q := V.ordered n (V.app F n)
    have qc := sharp_marked_ordered (sharp_literal_constructible_all_ordinals V Par (ord_mem ok nk))
      (tr _ _ xc yX)
    have eq : F = V.sUnion (V.pair A (V.singleton q)) := V.laws.ext _ _ fun z => by
      rw [V.laws.union_spec]
      constructor
      · intro hf
        obtain ⟨i,hi,rfl⟩ := fm.1 _ hf
        rcases (V.mem_succ _ _).mp hi with hn|rfl
        · exact ⟨A,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
            (nA _ _ hn).mp ((ag _ _ hi).mpr (fm.2 _ hi).2)⟩
        · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),
            (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
      · rintro ⟨L,hL,hz⟩
        rcases (V.laws.pair_spec _ _ _).mp hL with rfl|rfl
        · obtain ⟨i,hi,rfl⟩ := aM.1.1 _ hz
          exact (ag _ _ ((V.mem_succ _ _).mpr (.inl hi))).mp ((nA _ _ hi).mpr hz)
        · have eq := ((V.laws.pair_spec _ _ _).mp hz).elim id id
          exact eq.symm ▸ (fm.2 _ nk).2
    exact eq.symm ▸ sharp_marked_insert ac qc
  · let φ := (sharpBAddressPrefix 0 3 1 2).compile
    let w := push X (V.env R)
    have wc (i : Nat) : C (w i) := by
      cases i with | zero => exact xc | succ i => exact rc
    have form (n A : V.obj) (nc : C n) (ac : C A) :
        sharpClassSat V.mem C (push A (push n w)) φ ↔ sharpAddressPrefix V X R n A := by
      exact ((sharpBAddressPrefix 0 3 1 2).absolute C tr _ (fun i => by
        cases i with | zero => exact ac | succ i => cases i with
          | zero => exact nc | succ i => exact wc i)).trans (sharp_baddress_prefix_sat _ _ _ _ _)
    have fc (n : V.obj) (nk : V.mem n k) : ∃ A, C A ∧
        sharpClassSat V.mem C (push A (push n w)) φ ∧
        ∀ B, C B → sharpClassSat V.mem C (push B (push n w)) φ → B = A := by
      obtain ⟨A,ac,aM,_⟩ := earlier n nk
      have nc := sharp_literal_constructible_all_ordinals V Par (ord_mem ok nk)
      exact ⟨A,ac,(form n A nc ac).mpr aM,fun B bc hb =>
        sharp_address_prefix_unique tape.square ((form n B nc bc).mp hb) aM⟩
    obtain ⟨Y,yc,ry⟩ := sharp_marked_replacement V Par k
      (sharp_literal_constructible_all_ordinals V Par ok) φ w (fun i _ => wc i) fc
    have eq : F = V.sUnion Y := V.laws.ext _ _ fun z => by
      rw [V.laws.union_spec]
      constructor
      · intro hz
        obtain ⟨i,ik,rfl⟩ := fm.1 _ hz
        have ik' := ord_limit_succ ok su ik
        obtain ⟨A,ac,aM,nA⟩ := earlier _ ik'
        have nc := sharp_literal_constructible_all_ordinals V Par (sharp_succ_ordinal (ord_mem ok ik))
        exact ⟨A,(ry _).mpr ⟨ac,_,ik',(form _ _ nc ac).mpr aM⟩,
          (nA _ _ ((V.mem_succ _ _).mpr (.inr rfl))).mp ((ag _ _ ik).mpr hz)⟩
      · rintro ⟨A,ay,za⟩
        obtain ⟨ac,n,nk,h⟩ := (ry A).mp ay
        have nc := sharp_literal_constructible_all_ordinals V Par (ord_mem ok nk)
        obtain ⟨B,_,bM,nb⟩ := earlier _ nk
        have eq := sharp_address_prefix_unique tape.square ((form _ _ nc ac).mp h) bM
        subst A
        obtain ⟨i,in',rfl⟩ := bM.1.1 _ za
        exact (ag _ _ (ok.1 _ nk _ in')).mp ((nb _ _ in').mpr za)
    exact eq.symm ▸ sharp_marked_union yc

def sharpBConverse : SharpBoundedFormula :=
  .someMem 2 (.someMem 4 ((sharpBOrdered 2 1 0).and (sharpBAtPair 3 0 1)))

theorem sharp_bconverse_sat (z G X B : V.obj) :
    sharpBConverse.sat V (push z (push G (push X (V.env B)))) ↔
      ∃ x y, V.mem x X ∧ V.mem y B ∧ z = V.ordered x y ∧ V.atPair G y x := by
  unfold sharpBConverse
  simp only [SharpBoundedFormula.sat_someMem,SharpBoundedFormula.sat_and,
    sharp_bordered_sat,sharp_bat_pair_sat,push]
  exact ⟨fun ⟨x,hx,y,hy,e,h⟩ => ⟨x,y,hx,hy,e,h⟩,fun ⟨x,y,hx,hy,e,h⟩ => ⟨x,hx,y,hy,e,h⟩⟩

theorem sharp_marked_same_tape_address_in {α X R β f : V.obj} (tape : Tape V α X R β f) :
    sharpLiteralConstructible V Par f := by
  obtain ⟨G,orig,read⟩ := sharp_address_inverse_exists V tape
  have gc := sharp_marked_address_inverse_in (Par := Par) tape orig
  have xc := (sharp_marked_square_order (Par := Par) tape.square).1
  have bc := sharp_literal_constructible_all_ordinals V Par tape.ord
  obtain ⟨P,pc,pP⟩ := sharp_marked_actual_product xc bc
  let w := push G (push X (V.env β))
  have wc (i : Nat) : sharpLiteralConstructible V Par (w i) := by
    cases i with | zero => exact gc | succ n => cases n with | zero => exact xc | succ i => exact bc
  obtain ⟨F,fc,rf⟩ := sharp_marked_separation V Par P pc sharpBConverse.compile w (fun i _ => wc i)
  have tr := sharp_literal_constructible_transitive V Par
  have form (z : V.obj) (zp : V.mem z P) :=
    (sharpBConverse.absolute _ tr _ (fun n => by
      cases n with | zero => exact tr _ _ pc zp | succ n => exact wc n)).trans
        (sharp_bconverse_sat z G X β)
  have eq : F = f := V.laws.ext _ _ fun z => by
    rw [rf]
    constructor
    · rintro ⟨zp,h⟩
      obtain ⟨x,y,hx,hy,rfl,gy⟩ := (form _ zp).mp h
      exact (read _ _ hy hx).mp gy
    · intro zf
      obtain ⟨x,hx,rfl⟩ := tape.map.1 _ zf
      have yβ := (tape.map.2 _ hx).1
      have zp := (pP _).mpr ⟨x,_,hx,yβ,rfl⟩
      exact ⟨zp,(form _ zp).mpr ⟨x,_,hx,yβ,rfl,(read _ _ yβ hx).mpr zf⟩⟩
  exact eq ▸ fc

theorem sharp_marked_same_tape_decoded_edges {α X R β f B T g x : V.obj}
    (tape : Marked V α X R β f B T g x) :
    ∃ E, sharpLiteralConstructible V B E ∧ ∀ z, V.mem z E ↔
      ∃ i j, V.mem i α ∧ V.mem j α ∧ z = V.ordered i j ∧ V.mem (V.app g i) (V.app g j) :=
  sharp_marked_actual_decoded_edges tape (sharp_marked_same_tape_address_in tape.addresses)
end IU13B2.Dyadic.InternalTree.Loom
