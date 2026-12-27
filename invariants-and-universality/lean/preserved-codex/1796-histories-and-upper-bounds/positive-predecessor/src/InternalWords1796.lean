import RosterCharts1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

/-- An identity is a signed word equal to the identity element.
    Variable names and lengths range through the model's omega. -/
def WordSystem (M : ZFCModel.{0}) (W : M.obj) :=
  ∀ w, M.mem w W → ∃ n v s, w = M.ordered n (M.ordered v s) ∧
    M.mem n M.omega ∧ M.Map v n M.omega ∧ M.sub s n

def Letters (M : ZFCModel.{0}) (inv n v s a l : M.obj) :=
  ∀ j b x y, M.mem j n → M.atPair v j b → M.atPair a b x → M.atPair l j y →
    ((M.mem j s → M.atPair inv x y) ∧ (¬M.mem j s → y = x))

def Satisfies (W : M.obj) : Prop :=
  ∀ n v s, M.atPair W n (M.ordered v s) → M.mem n M.omega →
    M.Map v n M.omega → M.sub s n →
    ∀ a l x, M.Map a M.omega G.carrier → M.Map l n G.carrier →
      Letters M G.inv n v s a l → WordValue G l n x → x = G.id

def WordRules (M : ZFCModel.{0}) (O ω W A m e i : M.obj) :=
  ∀ n v s u, u = M.ordered v s → M.atPair W n u → M.mem n ω → M.Map v n ω → M.sub s n →
    ∀ a l x, M.Map a ω A → M.Map l n A → Letters M i n v s a l →
      RawWordValue M A m e O l n x → x = e

theorem dWordRules (M : ZFCModel.{0}) (O ω W A m e i : Nat) :
    M.D (fun s => WordRules M (s O) (s ω) (s W) (s A) (s m) (s e) (s i)) := by
  unfold WordRules Letters
  repeat first | apply dRawWordValue | apply D.graph | apply D.sub | apply D.atom |
    apply D.equal | apply D.atPair | apply D.orderedEq | apply D.both | apply D.neg |
    apply D.imp | apply D.every

theorem word_rules_iff {W : M.obj} :
    WordRules M M.empty M.omega W G.carrier G.mul G.id G.inv ↔ Satisfies G W := by
  constructor
  · intro h n v s w hn hv hs a l x ha hl b val
    exact h _ _ _ _ rfl w hn hv hs a l x ha hl b ((raw_word_value G hn hl).mpr val)
  · rintro h n v s _ rfl w hn hv hs a l x ha hl b val
    exact h _ _ _ w hn hv hs a l x ha hl b ((raw_word_value G hn hl).mp val)

variable {a l n v s : M.obj}

theorem letter_iff (hv : M.Map v n M.omega) (ha : M.Map a M.omega G.carrier)
    (hl : M.Map l n G.carrier) :
    Letters M G.inv n v s a l ↔ ∀ j, M.mem j n →
      (M.mem j s → M.app l j = G.inverse (M.app a (M.app v j))) ∧
      (¬M.mem j s → M.app l j = M.app a (M.app v j)) := by
  constructor
  · intro e j hj
    have r := e _ _ _ _ hj (hv.2 _ hj).2 (ha.2 _ (hv.2 _ hj).1).2 (hl.2 _ hj).2
    exact ⟨fun k => (map_at G.unary (r.1 k)).symm,r.2⟩
  · intro e j b x y hj jb bx jy
    rw [← map_at hv jb] at bx
    rw [← map_at ha bx,← map_at hl jy]
    refine ⟨fun h => ?_,(e j hj).2⟩
    rw [(e _ hj).1 h]
    exact (G.unary.2 _ (ha.2 _ (hv.2 _ hj).1).1).2

theorem eval_exists (hn : M.mem n M.omega) (hv : M.Map v n M.omega)
    (s : M.obj) (ha : M.Map a M.omega G.carrier) :
    ∃ l x, M.Map l n G.carrier ∧ Letters M G.inv n v s a l ∧ WordValue G l n x := by
  obtain ⟨R,h⟩ := M.relate n G.carrier (push v (push a (push s (M.env G.inv))))
    (fun r => ∀ b x, M.atPair (r 2) (r 0) b → M.atPair (r 3) b x →
      ((M.mem (r 0) (r 4) → M.atPair (r 5) x (r 1)) ∧ (¬M.mem (r 0) (r 4) → r 1 = x)))
    (by sets16410)
  change M.Rel n G.carrier R (fun j y => ∀ b x, M.atPair v j b → M.atPair a b x →
    ((M.mem j s → M.atPair G.inv x y) ∧ (¬M.mem j s → y = x))) at h
  obtain ⟨l,m,e⟩ := ZFCModel.select h (fun j hj => by
    have hx := (ha.2 _ (hv.2 _ hj).1).1
    by_cases neg : M.mem j s
    · refine ⟨_,inverse_mem G hx,fun b x jb bx => ⟨fun _ => ?_,fun no => (no neg).elim⟩⟩
      rw [← map_at hv jb] at bx
      rw [← map_at ha bx]
      exact (G.unary.2 _ hx).2
    · refine ⟨_,hx,fun b x jb bx => ⟨fun p => (neg p).elim,fun _ => ?_⟩⟩
      rw [← map_at hv jb] at bx
      exact map_at ha bx)
  obtain ⟨p,u⟩ := word_scan_exists G hn m
  refine ⟨l,_,m,?_,p,u,(u.map.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).2⟩
  intro j b x y hj jb bx jy
  rw [← map_at m jy]
  exact e _ hj _ _ jb bx

theorem post {A B C f g : M.obj} (u : M.Map f A B) (v : M.Map g B C) :
    ∃ h, M.Map h A C ∧ ∀ x, M.mem x A → M.app h x = M.app g (M.app f x) := by
  obtain ⟨R,r⟩ := M.relate A C (push f (M.env g))
    (fun s => ∃ y, M.atPair (s 2) (s 0) y ∧ M.atPair (s 3) y (s 1)) (by sets16410)
  obtain ⟨h,m,e⟩ := ZFCModel.select r (fun x hx =>
    ⟨_,(v.2 _ (u.2 _ hx).1).1,_,(u.2 _ hx).2,(v.2 _ (u.2 _ hx).1).2⟩)
  refine ⟨h,m,fun x hx => ?_⟩
  obtain ⟨y,xy,yz⟩ := e _ hx
  change M.atPair f x y at xy
  rw [map_at u xy]
  exact (map_at v yz).symm

end IU1796.Ground
