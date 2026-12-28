import CanvasCompatible1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Canvas
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
namespace System
variable {g : System V}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}

theorem word_ch (ch : V.Equinum (V.power V.omega) V.omegaOne)
    (w : Words V X Y L R V.omega) : V.AtMost Y V.omegaOne := by
  by_contra bad
  have n := V.laws.omegaTwo_spec
  obtain ⟨D,s,l,b⟩ := critical_size n bad
  obtain ⟨U,u,h⟩ := bound_letters (inf_two V) (sub_bound (inf_sub (inf_two V))) w s l
  obtain ⟨Z,d,_,j⟩ := critical_size n (V.cantor _)
  have f := word_bound_small (omegaInf V) (inf_one V) ch h
    (IU16410.ZFCModel.trans u (IU16410.ZFCModel.trans j (sub_bound d)))
  exact smaller n.1 n.2.1 (IU16410.ZFCModel.trans b f)

theorem ch_chain (ch : V.Equinum (V.power V.omega) V.omegaOne)
    (u : SignedOrder P V.omega) : Chain P V.omegaOne := by
  obtain ⟨X,L,N,h⟩ := u
  intro B b
  obtain ⟨Y,y⟩ := V.defineRel B X L (h.pos (DF.here _).up (DF.here _))
  obtain ⟨Z,z⟩ := V.defineRel B X N (h.neg (DF.here _).up (DF.here _))
  have width {M : V.obj → V.obj → Prop} {F} (d : V.Rel B X F M)
      (n : ∀ p, P.valid p → Narrow V V.omega (M p)) : Width V X B F V.omega := by
    intro p hp
    obtain ⟨S,s,v⟩ := n _ (b.1 _ hp)
    obtain ⟨T,t⟩ := V.defineSet X (V.atPair F p) (by slots1634)
    refine ⟨T,t,IU16410.ZFCModel.trans (sub_bound ?_) s⟩
    intro x hx
    obtain ⟨j,k⟩ := (t _).mp hx
    exact v _ ((d.2 _ _ hp j).mp k)
  refine word_ch (X:=X) (L:=Y) (R:=Z) ch
    ⟨width y (fun _ i => (h.small _ i).1),width z (fun _ i => (h.small _ i).2),?_,?_⟩
  · intro i j x hx l r
    exact h.separate _ (b.1 _ j) _ ((y.2 _ _ j hx).mp l) ((z.2 _ _ j hx).mp r)
  intro i j hi hj ne
  obtain ⟨x,hx,l,r⟩ := h.oppose i j (b.1 _ hi) (b.1 _ hj) fun k => ne (b.2 _ _ hi hj k)
  exact ⟨x,hx,(y.2 _ _ hi hx).mpr l,(z.2 _ _ hj hx).mpr r⟩

theorem chain (g : System V) : Chain g.full V.omegaOne := ch_chain g.prepared.2.1 g.signed

theorem preserve (g : System V) (u : Generic g.full G) (h : o ∈ G) :
    Preserves (g.coded V.omegaTwo) u o := by
  rintro x ⟨m,rfl|l⟩
  · exact (world _ _ h).natural
  rcases V.laws.omegaOne_spec.2.2 _ m l with rfl|y
  · exact closed_one _ (g.closed _) _ h
  exact chain_preserves _ _ h g.chain (inf_one V) m y

theorem axioms (g : System V) (u : Generic g.full G) (h : o ∈ G) :
    (carrier (g.coded V.omegaTwo) u o).ZFC :=
  zfc_of_preservation _ _ h (g.preserve u h)

theorem third (g : System V) (u : Generic g.full G) (h : o ∈ G) :
    (carrier (g.coded V.omegaTwo) u o).Next (inc u o V.omegaTwo) (inc u o g.T) :=
  inc_next _ _ h g.prepared.1 (g.preserve u h _ (higher (inf_two V) g.prepared.1))
end System
end Canvas
end
end IU1634.Native
