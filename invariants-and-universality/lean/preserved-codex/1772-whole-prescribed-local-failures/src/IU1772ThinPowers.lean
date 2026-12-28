import IU1772ThinTransport
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
open IUActualGroundForcing ZFSet
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


theorem next_below (nt : Initial M n) (a : Next M i t) (hi : i ∈ n) : t ⊆ n := by
  rcases comparable a.2.1.1 nt.1 with h|h
  · exact h
  by_cases k : n = t
  · exact k ▸ h
  exact (a.2.2 n (ord_cut nt.1 a.2.1.1 h k) ⟨hi,nt⟩).elim

theorem power_step (W : Space M) (H : Hyp M D L) (hn : Indexed M n) (reg : Regular M n)
    (dn : D ∈ n) (hi : i ∈ D) (hm : k ∈ M) (l : Step k j)
    (ha : Pow M j A) (hb : Pow M k R) (b : Below M R n) : Below M A n := by
  have hd := W.down hn.1 dn
  have im := W.down hd hi
  have sn := reg.1.1.1 _ dn _ hi
  let B := pairSep (fun a v => split M v fun r d =>
    (∀ x ∈ k, x ∈ a ↔ x ∈ r) ∧ (k ∈ a ∧ d = D ∨ k ∉ a ∧ d = i)) A (prod R n)
  have v := (two hd im).cons hm
  have rn := Indexed.product W H (show Indexed M R from ⟨hb.1,hn.2.imp fun _ k =>
    ⟨k.1,k.2.1,compose_injections W hb.1 hn.1 k.1 b k.2.2⟩⟩) hn
  have bm : B ∈ M := relation W ha.1 rn.1 v _
    (splitTest W Slot.new (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) r d => (∀ x ∈ k, x ∈ w.2.1 ↔ x ∈ r) ∧
      (k ∈ w.2.1 ∧ d = D ∨ k ∉ w.2.1 ∧ d = i))
      ((Test.every W (parameter v 0).up.up.up.up
        ((Test.mem Slot.new Slot.new.up.up.up.up).iff (Test.mem Slot.new Slot.new.up.up))).and
        (((Test.mem (parameter v 0).up.up.up.up Slot.new.up.up.up).and
          (Test.eq Slot.new (parameter v 1).up.up.up.up)).or
          ((Test.mem (parameter v 0).up.up.up.up Slot.new.up.up.up).not.and
            (Test.eq Slot.new (parameter v 2).up.up.up.up)))))
  have into : Below M A (prod R n) := by
    apply thin_relation W ha.1 rn bm
    · intro a am
      have m := (ha.2 _).mp am
      have r := inter_mem W m.1 hm
      have b := (hb.2 _).mpr ⟨r,fun _ k => (mem_inter.mp k).2⟩
      have ex : ∃ d ∈ n, k ∈ a ∧ d = D ∨ k ∉ a ∧ d = i := by
        by_cases p : k ∈ a
        · exact ⟨_,dn,.inl ⟨p,rfl⟩⟩
        exact ⟨_,sn,.inr ⟨p,rfl⟩⟩
      obtain ⟨d,m',q⟩ := ex
      have p := pair_mem_prod.mpr ⟨b,m'⟩
      exact ⟨_,p,rel_pair.mpr ⟨am,p,split_iff.mpr ⟨r,W.down hn.1 m',
        fun _ t => (mem_inter.trans (and_iff_left t)).symm,q⟩⟩⟩
    intro a a' z p q
    obtain ⟨x,_,y,_,rfl⟩ := mem_prod.mp (rel_pair.mp p).2.1
    obtain ⟨_,_,u,t⟩ := split_iff.mp (rel_pair.mp p).2.2
    obtain ⟨_,_,u',t'⟩ := split_iff.mp (rel_pair.mp q).2.2
    have neq : i ≠ D := fun e => by subst i; exact mem_asymm hi hi
    apply ZFSet.ext
    intro w
    by_cases k' : w ∈ j
    · rcases l.2.2 _ k' with m|rfl
      · exact (u _ m).trans (u' _ m).symm
      rcases t with ⟨t,rfl⟩|⟨t,rfl⟩ <;> rcases t' with ⟨t',e⟩|⟨t',e⟩
      · exact iff_of_true t t'
      · exact (neq e.symm).elim
      · exact (neq e).elim
      exact iff_of_false t t'
    exact iff_of_false (fun k => k' (((ha.2 _).mp (rel_pair.mp p).1).2 k))
      (fun k => k' (((ha.2 _).mp (rel_pair.mp q).1).2 k))
  exact compose_injections W ha.1 (W.prod hn.1 hn.1) hn.1
    (compose_injections W ha.1 rn.1 (W.prod hn.1 hn.1) into
      (times W hb.1 hn.1 hn.1 hn.1 b (identity_below W hn.1 (fun _ m => m))))
    (square W H hn reg dn hi)

theorem local_power (W : Space M) (H : Hyp M D L) (hn : Indexed M n) (reg : Regular M n)
    (dn : D ∈ n) (hi : i ∈ D) (hk : k ∈ n) (ha : Pow M k A) : Below M A n := by
  induction k using ZFSet.inductionOn generalizing A with
  | _ k ih =>
    have km := W.down hn.1 hk
    have o := reg.1.1.sub hk
    have prior (x) (l : x ∈ k) (X) (p : Pow M x X) :=
      ih x l (reg.1.1.1 _ hk _ l) p
    by_cases b : ∃ j ∈ k, Below M k j
    · obtain ⟨j,l,h⟩ := b
      have jm := W.down km l
      obtain ⟨Y,hy⟩ := W.power jm
      exact compose_injections W ha.1 hy.1 hn.1 (power_inj W km jm ha hy h) (prior _ l _ hy)
    have ini : Initial M k := ⟨o,fun _ l v => b ⟨_,l,v⟩⟩
    by_cases fin : FiniteOrdinal k
    · by_cases ne : Nonvoid k
      · obtain ⟨j,l,s⟩ := fin.2.1 ne
        have jm := W.down km l
        obtain ⟨Y,hy⟩ := W.power jm
        exact power_step W H hn reg dn hi jm s ha hy (prior _ l _ hy)
      have one (x) (l : x ∈ A) : x = ∅ :=
        (eq_empty _).mpr (fun y m => ne ⟨y,((ha.2 _).mp l).2 m,rfl⟩)
      have b := W.prod ha.1 (singleton_mem W (W.down hn.1 dn))
      exact thin_relation W ha.1 hn b
        (fun _ l => ⟨_,dn,pair_mem_prod.mpr ⟨l,mem_singleton.mpr rfl⟩⟩)
        (fun _ _ _ l r => (one _ (pair_mem_prod.mp l).1).trans (one _ (pair_mem_prod.mp r).1).symm)
    obtain ⟨s,sm,nx,B,bm,kp,f,fm,inj,_⟩ := H.gch k km ⟨ini,fin⟩
    have sub : A ⊆ B := by
      intro x l
      obtain ⟨u,v⟩ := (ha.2 _).mp l
      exact (kp _ u).mpr (fun _ m => v m)
    exact compose_injections W ha.1 sm hn.1 (restrict_below W ha.1 bm sm sub ⟨f,fm,inj⟩)
      (identity_below W sm (next_below reg.1 nx hk))

end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end
