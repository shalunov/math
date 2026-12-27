import P8111Result

/-! One literal announcement, one absolute True reachability table and its selected strategy. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Phase
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {B F G H J P Q R U W X Y A D' a b f g h p s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


structure Setup (c : ClosedPayoff T P) (k : N M) (s A z a Q w f B F X G t : M.obj) : Prop where
  strategy : Strategy (arena c k) True s
  offer : Fixed.Shared c k s A z a Q w f
  region : Positive.Region T P Q B F X G
  down : Reachability.Descending region.tree.tree
    (Reachability.goals region.tree.tree (missing T P)) True X G t

theorem prepare (ac : Brief824.Relative.choice M.toSets)
    (v : Strategy (arena c k) True s) (d : Fixed.Shared c k s A z a Q w f) :
    ∃ B F X G t, Setup c k s A z a Q w f B F X G t := by
  obtain ⟨B,F,X,G,r⟩ := Positive.region d.readback.second.1 P
  obtain ⟨t,h⟩ := r.stable.strategy ac
  exact ⟨B,F,X,G,t,v,d,r,h⟩

theorem Setup.stem (d : Setup c k s A z a Q w f B F X G t) : M.mem f Q :=
  d.offer.readback.second.2.1

theorem Setup.odd (d : Setup c k s A z a Q w f B F X G t) :
    Turn False (depth T f) := by rw [d.offer.readback.stem_length]; exact reply_turn k

theorem Setup.matching (d : Setup c k s A z a Q w f B F X G t)
    (v : M.mem h T.nodes) (l : Below T f h) :
    Fixed.Shared c k s h z a Q w f ∧ Fixed.Matched k h a ∧ cut h (reply k) = f := by
  have e := d.offer.readback
  have j := e.extension.transitive l v
  have r := j.2
  rw [e.prefix_length] at r
  have u := l
  rw [Below,e.stem_length] at u
  have o := d.offer.agree v u.1 (fun i t => by rw [← cut_get A t,← r,cut_get _ t])
  exact ⟨o,o.matched.mpr u.2,u.2⟩

theorem Setup.opponent (d : Setup c k s A z a Q w f B F X G t)
    (v : M.mem h Q) (l : Below T f h) (r : Turn False (depth T h)) (a' : OptionAt T h x) :
    M.mem (snoc h (depth T h) x) Q := by
  have o := d.offer.readback
  obtain ⟨i,e⟩ := IU821FO.apart l.1
  have j := Reachability.local_turn (depth T f) i
  rw [Fixed.first_false o.stem_length,← e] at j
  apply (second_opponent o.second v l e (j.mp r) a'.1).mpr
  rw [o.retained]
  have u := d.region.tree.sub _ v
  exact (mem_res _ _ _ _).mpr ⟨a'.2,.inl
    (o.extension.transitive (l.transitive (child u a'.1) a'.2) a'.2)⟩

theorem next_length (v : M.mem h T.nodes) (u : M.mem x T.alphabet) :
    depth T (snoc h (depth T h) x) = S (depth T h) :=
  ((finite_node (T:=T) v).snoc_map u).length

theorem persist (v : M.mem h T.nodes) (l : Below T g h) (m : M.mem g (missing T P)) :
    M.mem h (missing T P) := by
  refine (missing_iff _ _ _).mpr ⟨v,fun p r e => ((missing_iff _ _ _).mp m).2 p r ?_⟩
  rw [← r.1.cut_cut (down (depth T h)) l.1,e,l.2]

theorem fits_finish (v : M.mem h T.nodes) (l : finish k ≤ depth T h)
    (j : n ≤ finish k) (e : M.mem (cut h n) (missing T P)) :
    Negative.Available T P k h ∧ Negative.first T P k h = finish k ∧
    Negative.witness T P k h = cut h (finish k) := by
  have a := persist (T.closed _ v _ l) (Negative.ordered_cuts v j l) e
  have u : Negative.Available T P k h := ⟨_,refl _,l,a⟩
  have b := (Negative.first_iff u (finish k)).mpr
    ⟨refl _,l,a,fun _ r t => (nlt r t).elim⟩
  exact ⟨u,b,by rw [Negative.witness,b]⟩

end IU8111DC.TreeGame.Challenge.Phase
