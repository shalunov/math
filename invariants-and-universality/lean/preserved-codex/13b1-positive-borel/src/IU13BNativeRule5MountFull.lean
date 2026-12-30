import IU13BNativeRule5MountRun
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
set_option maxRecDepth 12000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.RankClock
open IU13B2.Dyadic.InternalTree.Loom IU13B1.NativeProjection
namespace IU13B1.NativeGstar.Rule5Mount
variable {V : ZFCModel.{0}}

variable {b : GStarAtoms V} {d : Book V}
variable {δ W θ Tower Tree T Clock K Sats νL x y Codes Free Largest Inside Inacc Stretch Payload
  Marks Lang Raw Names F PP Par Var EncName namedδ rankX Bound Pairs Real : V.obj}
variable {J Z Kraw append raw ii typ X root inp G full : V.obj}

/-- Form the diagonal of the histories inside V and prove by internal
induction that every earlier packet appears there unchanged. -/
theorem RawTables.diagonal (tab : RawTables V b d J Z Kraw append raw)
    (book : Mounted V b Payload Marks rankX d)
    (im : V.Map ii d.H d.Moves) (tm : V.Map typ J Z)
    (out : OutputHistory V d.H b.X d.Length ii typ raw root X inp G)
    (reply : Replies V b ii typ G) :
    ∃ full, V.Map full V.omega d.Packets ∧
      (∀ n, V.mem n V.omega → V.sub (V.app d.Tape (V.app G n)) full) ∧
      ∀ j, V.mem j V.omega → ∃ r : GStarRound V, V.app full j = packet r ∧ r.x = V.app inp j ∧
        V.app ii (V.app G j) = IITriple V r.l r.t r.u ∧ GStarI b r := by
  have gm := out.2.1
  have tapes (n) (nw : V.mem n V.omega) : V.Map (V.app d.Tape (V.app G n)) n d.Packets := by
    have a := (book.decode _ (gm.2 _ nw).1).1
    rwa [(out.2.2.2 _ nw).2.2.1] at a
  obtain ⟨full,rel⟩ := V.relate V.omega d.Packets (push G (V.env d.Tape))
    (fun q => ∃ k h t, (∀ a, V.mem a k ↔ V.mem a (q 0) ∨ a = q 0) ∧
      V.atPair (q 2) k h ∧ V.atPair (q 3) h t ∧ V.atPair t (q 0) (q 1))
    (by sets16410)
  change V.Rel V.omega d.Packets full (fun i y =>
    ∃ k h t, (∀ a, V.mem a k ↔ V.mem a i ∨ a = i) ∧
      V.atPair G k h ∧ V.atPair d.Tape h t ∧ V.atPair t i y) at rel
  have hit (n) (nw : V.mem n V.omega) :=
    (tapes _ (V.laws.infinity.1.2 _ nw)).2 n ((V.mem_succ _ _).mpr (.inr rfl))
  obtain ⟨fm,_⟩ := rel.map (by
    intro i iw
    have is := gm.2 _ (V.laws.infinity.1.2 _ iw)
    refine ⟨_,(hit _ iw).1,⟨V.succ i,_,_,fun a => V.mem_succ _ a,is.2,
      (book.tape.2 _ is.1).2,(hit _ iw).2⟩,?_⟩
    rintro y _ ⟨k,h,t,sk,gh,ht,ty⟩
    have ke := V.laws.ext k (V.succ i) (fun a => (sk a).trans (V.mem_succ _ _).symm)
    subst k
    rw [←map_at book.tape ht,←map_at gm gh] at ty
    exact (map_at (tapes _ (V.laws.infinity.1.2 _ iw)) ty).symm)
  have all : ∀ n, V.mem n V.omega → ∀ h t, V.atPair G n h → V.atPair d.Tape h t → V.sub t full := by
    refine V.induct (push G (push d.Tape (V.env full)))
      (fun s => ∀ h t, V.atPair (s 1) (s 0) h → V.atPair (s 2) h t → V.sub t (s 3))
      (by unfold Sets.sub; sets16410) ?_ ?_
    · intro h t gh ht z hz
      change V.atPair G V.empty h at gh
      change V.atPair d.Tape h t at ht
      rw [←map_at book.tape ht,←map_at gm gh] at hz
      obtain ⟨i,hi,_⟩ := (tapes _ V.laws.infinity.1.1).1 _ hz
      exact (V.laws.empty_spec _ hi).elim
    · intro n nw ih h t gh ht z hz
      change V.atPair G (V.succ n) h at gh
      change V.atPair d.Tape h t at ht
      change V.mem z full
      rw [←map_at book.tape ht,←map_at gm gh] at hz
      have ns := V.laws.infinity.1.2 _ nw
      have new := tapes _ ns
      obtain ⟨i,hi,rfl⟩ := new.1 _ hz
      rcases (V.mem_succ _ _).mp hi with lt|rfl
      · have old := (tapes _ nw).2 _ lt
        have sub := (tab.selected_append book im tm out reply nw).1
        rw [map_at new (sub _ old.2)]
        exact ih _ _ (gm.2 _ nw).2 (book.tape.2 _ (gm.2 _ nw).1).2 _ old.2
      · exact (rel.2 _ _ nw (hit _ nw).1).mpr ⟨V.succ i,_,_,fun a => V.mem_succ _ a,
          (gm.2 _ ns).2,(book.tape.2 _ (gm.2 _ ns).1).2,hz⟩
  have pre (n) (nw : V.mem n V.omega) :=
    all _ nw _ _ (gm.2 _ nw).2 (book.tape.2 _ (gm.2 _ nw).1).2
  exact ⟨full,fm,pre,fun _ jw => tab.selected_full book im tm out reply fm pre jw⟩

end IU13B1.NativeGstar.Rule5Mount
