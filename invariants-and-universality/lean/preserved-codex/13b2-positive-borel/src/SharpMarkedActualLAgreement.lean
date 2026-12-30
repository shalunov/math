import SharpMarkedWholeHistory
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 48000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I : V.obj → Prop} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}

theorem sharp_inner_ordinal_absolute (Z : SharpActualInnerZF V I) {x : V.obj} (xc : I x)
    (s : Nat → V.obj) :
    sharpClassSat V.mem I (push x s) sharpBoundedOrd ↔ V.Ordinal x := by
  classical
  simp only [sharpBoundedOrd,sharpOrdAnd,sharpOrdOr,sharpClassSat,push]
  simp only [imp_false,not_imp,not_not]
  have t := Z.transitive
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨?_,?_,?_⟩
    · intro y yx z zy
      exact a y (t _ _ xc yx) z (t _ _ (t _ _ xc yx) zy) yx zy
    · intro y yx z zy w wz
      exact b y (t _ _ xc yx) z (t _ _ (t _ _ xc yx) zy)
        w (t _ _ (t _ _ (t _ _ xc yx) zy) wz) yx zy wz
    · intro y z yx zx
      by_cases eq : y = z
      · exact .inl eq
      by_cases yz : V.mem y z
      · exact .inr (.inl yz)
      · exact .inr (.inr (c y (t _ _ xc yx) z (t _ _ xc zx) yx zx eq yz))
  · intro o
    refine ⟨?_,?_,?_⟩
    · exact fun y _ z _ yx zy => o.1 _ yx _ zy
    · exact fun y _ z _ w _ yx zy wz => o.2.1 _ yx _ zy _ wz
    · intro y _ z _ yx zx eq yz
      rcases o.2.2 _ _ yx zx with d|d|d
      · exact (eq d).elim
      · exact (yz d).elim
      · exact d

def sharpLHistorySlots : Nat → Nat
  | 0 => 1 | 1 => 2 | n+2 => n+4

def sharpFActualNewL : Formula :=
  sharpFEx (sharpFAnd sharpBoundedOrd
    (sharpFEx (sharpFEx (sharpFAnd (sharpRename sharpLHistorySlots sharpFNewHistory)
      (sharpFAnd (sharpBAtPair 1 2 0).compile (.mem 3 0))))))

theorem sharp_marked_actual_new_L_agreement (M : Presentation O) (g : Generic O S)
    (G : SharpGroundGrammarBank V) {B : V.obj}
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (gc : sharpLiteralConstructible V B G.data)
    {A x : (extension M g).obj} (ac : sharpMarkedGenericImage M g B A)
    (xc : sharpMarkedGenericImage M g B x) :
    sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B)
      (push x (sharpMarkedHistoryParameters M g G A)) sharpFActualNewL ↔
      sharpLiteralConstructible (extension M g) A x := by
  let E := extension M g
  let I := sharpMarkedGenericImage M g B
  let Z := sharp_marked_name_image_ZF M g pc lc
  let w := sharpMarkedHistoryParameters M g G A
  let s := push x w
  have sc := sharp_inner_env_push (sharp_marked_history_parameters_in M g G pc lc gc ac) xc
  let t (a F y : E.obj) := push y (push F (push a s))
  have read (a F y : E.obj) (ao : E.Ordinal a) (fc : I F) :
      sharpClassSat E.mem I (t a F y) (sharpRename sharpLHistorySlots sharpFNewHistory) ↔
        relativeHistory E (sharpMarkedDefBase E A) a F := by
    have eq : t a F y ∘ sharpLHistorySlots = push F (push a w) := by
      funext n
      rcases n with _|_|n <;> rfl
    rw [sharp_class_rename,eq]
    exact sharp_marked_new_history_absolute M g G pc lc gc ac ao fc
  have edge (a F y : E.obj) (ai : I a) (fi : I F) (yi : I y) :
      sharpClassSat E.mem I (t a F y) (sharpBAtPair 1 2 0).compile ↔ E.atPair F a y :=
    ((sharpBAtPair 1 2 0).absolute I Z.transitive _
      (sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push sc ai) fi) yi)).trans
      (sharp_bat_pair_sat _ _ _ _)
  unfold sharpFActualNewL
  simp only [sharp_sat_exist_class,sharp_sat_and_class]
  exact ⟨fun ⟨a,ai,ast,F,fi,y,yi,fh,row,xy⟩ => by
    have ao := (sharp_inner_ordinal_absolute Z ai s).mp ast
    exact ⟨a,y,ao,⟨F,(read a F y ao fi).mp fh,(edge a F y ai fi yi).mp row⟩,xy⟩,
    fun ⟨a,y,ao,⟨F,fh,row⟩,xy⟩ => by
      have ai := Z.ordinals a ao
      have fi := sharp_marked_whole_history_in M g G pc lc gc ac ao fh
      have yi := (sharp_inner_graph_fields Z fi row).2
      exact ⟨a,ai,(sharp_inner_ordinal_absolute Z ai s).mpr ao,F,fi,y,yi,
        (read a F y ao fi).mpr fh,(edge a F y ai fi yi).mpr row,xy⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
