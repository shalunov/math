import IU11121RowsScaleLocal
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}

theorem capped_multiply (mf : V.Map f T V.omega) (a d : Iℕ V) :
    ∃ u, V.Map u T V.omega ∧ (∀ v, V.mem v T → V.sub (V.app u v) a.val) ∧
      ∀ v, V.mem v T → number V (V.app f v) * d ≤ a →
        V.app u v = (number V (V.app f v) * d).val := by
  obtain ⟨R,rr⟩ := V.relate T V.omega (push f (push a.val (push d.val (V.env V.empty))))
    (fun z => ∃ w y, V.atPair (z 2) (z 0) w ∧ NatMul V.toSets w (z 4) y ∧
      (V.sub y (z 3) ∧ z 1 = y ∨ ¬ V.sub y (z 3) ∧ z 1 = z 5))
    (by repeat' first | apply codeNatMul | apply D.atPair | apply D.sub | apply D.equal | apply D.neg | apply D.either | apply D.some | apply D.both)
  obtain ⟨u,mu,rd⟩ := select rr (by
    intro v mv
    let x := number V (V.app f v)*d
    have mul : NatMul V.toSets (V.app f v) d.val x.val := by
      nth_rw 1 [← num_recover (mf.2 _ mv).1]
      exact mul_iff.mpr rfl
    by_cases e : x ≤ a
    · exact ⟨_,x.num,_,_,(mf.2 _ mv).2,mul,.inl ⟨e,rfl⟩⟩
    exact ⟨_,V.laws.infinity.1.1,_,_,(mf.2 _ mv).2,mul,.inr ⟨e,rfl⟩⟩)
  refine ⟨u,mu,?_,?_⟩
  · intro v mv
    obtain ⟨w,y,_,_,h⟩ := rd _ mv
    rcases h with ⟨le,eq⟩|⟨_,eq⟩
    · rw [show V.app u v = y from eq]
      exact le
    rw [show V.app u v = V.empty from eq]
    exact fun _ l => (V.laws.empty_spec _ l).elim
  intro v mv le
  obtain ⟨w,y,p,mul,h⟩ := rd _ mv
  have we := map_at mf (show V.atPair f v w from p)
  change NatMul V.toSets w d.val y at mul
  rw [← we,← num_recover (mf.2 _ mv).1,mul_iff] at mul
  subst y
  exact (h.resolve_right (fun t => t.1 le)).2

theorem scale_truncation (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (tr : Truncation V κ N p T f b j)
    {a d l : Iℕ V} (ap : 0 < a) (le : V.sub l.val j)
    (bd : ∀ v k, V.mem v T → Node V.toSets κ N v k → V.mem k (V.succ l.val) →
      d * number V (V.app f v) < a * number V b) :
    ∃ u, Truncation V κ N p T u (a * number V b).val l.val ∧
      ∀ v k, V.mem v T → Node V.toSets κ N v k → V.mem k (V.succ l.val) →
        V.app u v = (number V (V.app f v) * d).val := by
  obtain ⟨u,mu,bnd,ev⟩ := capped_multiply tr.1 (a * number V b) d
  have eq (v k) (mv : V.mem v T) (nd : Node V.toSets κ N v k) (mk : V.mem k (V.succ l.val)) :
      V.app u v = (number V (V.app f v) * d).val :=
    ev v mv (by rw [mul_comm]; exact (bd v k mv nd mk).le)
  refine ⟨u,⟨mu,?_,ProductSpace.N.pos.mp (times_pos ap (trunc_pos tr)),bnd,?_⟩,eq⟩
  · exact (a * number V b).num
  intro s k n g P ms cell mk
  have nd := (cell_data tree ms cell).1
  refine scale_local std sc ms nd tr.1 (tr.2.2.2.2 s k n g P ms cell (le _ mk)) d bnd
    (eq s k ms nd ((V.mem_succ _ _).mpr (.inl mk))) ?_
  intro v ch
  apply eq v _ ch.1 ch.2.1
  have kl : (show Iℕ V from ⟨k,nd.1⟩) < l := ProductSpace.N.lt.mpr mk
  have hi := (step_le.mpr kl).trans_lt (plus_incr l ProductSpace.N.one_pos)
  have mem := ProductSpace.N.lt.mp hi
  rw [next_val,next_val] at mem
  exact mem

end
end IU11121.Spectra.FreshRows
