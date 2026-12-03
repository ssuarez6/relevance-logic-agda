module Subscript where

open import Data.String using (String)
open import Data.Nat using (ℕ; _≡ᵇ_; zero; suc)
open import Data.Bool using (Bool; true; false; _∨_)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

data Form : Set where
  Var : String → Form
  _⇒_ : Form → Form → Form

variable
  X Y Z : Form

infixr 6 _⇒_ _⋃_

data Axiom : Form → Set where
  identity         : Axiom (X ⇒ X)
  suffixing        : Axiom ((X ⇒ Y) ⇒ ((Y ⇒ Z) ⇒ (X ⇒ Z)))
  permutation      : Axiom ((X ⇒ (Y ⇒ Z)) ⇒ (Y ⇒ (X ⇒ Z)))
  self-dist        : Axiom ((X ⇒ (Y ⇒ Z)) ⇒ ((X ⇒ Y) ⇒ (X ⇒ Z)))

-- Subscript as a characteristic function
Subscript : Set
Subscript = ℕ → Bool

-- Empty Subscript
∅ : Subscript
∅ = λ _ → false

-- Singleton Subscript
｛_｝ : ℕ → Subscript
｛ k ｝ = λ i → i ≡ᵇ k

-- Subscript union
_⋃_ : Subscript → Subscript → Subscript
(α ⋃ β) i = α i ∨ β i

-- Context as a partial map 
Ctx : Set
Ctx = ℕ → Maybe Form

-- Empty Context
∅Γ : Ctx
∅Γ = λ _ → nothing

-- examples
p q : Form
p = Var "p"
q = Var "q"

Γ : Ctx
Γ 0 = just p
Γ 1 = just (p ⇒ q)
Γ _ = nothing

α : Subscript
α = ｛ 0 ｝ ⋃ ｛ 1 ｝

ctx-ex1 : Γ 0 ≡ just p
ctx-ex1 = refl

ctx-ex2 : Γ 2 ≡ nothing
ctx-ex2 = refl

subscript-ex1 : α 1 ≡ true
subscript-ex1 = refl

subscript-ex2 : α 3 ≡ false
subscript-ex2 = refl

infix 4 _≈_ _⊢_[_]

-- Equality on subscripts
_≈_ : (σ τ : Subscript) → Set
σ ≈ τ = (i : ℕ) → σ i ≡ τ i

union-comm : (σ τ : Subscript) → (σ ⋃ τ) ≈ (τ ⋃ σ)
union-comm σ τ i with σ i | τ i
... | true  | true   = refl
... | true  | false  = refl
... | false | true   = refl
... | false | false  = refl

extend : (Δ : Ctx) → (k : ℕ) → (A : Form) → Ctx
extend Δ k A i with i ≡ᵇ k
... | true  = just A
... | false = Δ i

-- There is a derivation of A using assumptions available in Δ
-- whose dependency set is exactly σ
data _⊢_[_] : Ctx → Form → Subscript → Set where
  -- an axiom instance is derived with no assumptions
  ax : (Δ : Ctx) → (A : Form) →
       Axiom A →
       Δ ⊢ A [ ∅ ]

  -- an available assumption is derived using its own label
  hyp : (Δ : Ctx) → (A : Form) → (k : ℕ) →
        Δ k ≡ just A →
        Δ ⊢ A [ ｛ k ｝ ]

  -- apply modus ponens and combine dependencies
  mp  : (Δ : Ctx) → (A B : Form) → (σ τ : Subscript) →
        Δ ⊢ (A ⇒ B) [ σ ] →
        Δ ⊢ A [ τ ] →
        Δ ⊢ B [ σ ⋃ τ ]

  -- replace a dependency annotation with an equal set
  sub : (Δ : Ctx) → (A : Form) → (σ τ : Subscript) →
        σ ≈ τ →
        Δ ⊢ A [ σ ] →
        Δ ⊢ A [ τ ]

  -- implication introduction
  ⇒I : (Δ : Ctx) → (A B : Form) → (σ : Subscript) → (k : ℕ) →
       Δ k ≡ nothing →                         -- label k unused in context
       σ k ≡ false →                           -- dependency at k is excluded
       (extend Δ k A) ⊢ B [ σ ⋃ ｛ k ｝ ] →     -- assuming A at k we derive B
       Δ ⊢ (A ⇒ B) [ σ ]                       -- deriving A ⇒ B discharging k

ex-ax : ∅Γ ⊢ (p ⇒ p) [ ∅ ]
ex-ax = ax ∅Γ (p ⇒ p) identity

ex-p : Γ ⊢ p [ ｛ 0 ｝ ]
ex-p = hyp Γ p 0 refl

ex-p⇒q : Γ ⊢ (p ⇒ q) [ ｛ 1 ｝ ]
ex-p⇒q = hyp Γ (p ⇒ q) 1 refl

ex-mp : Γ ⊢ q [ ｛ 1 ｝ ⋃ ｛ 0 ｝ ]
ex-mp = mp Γ p q ｛ 1 ｝ ｛ 0 ｝ ex-p⇒q ex-p

swap-10 : ( ｛ 1 ｝ ⋃ ｛ 0 ｝ ) ≈ α
swap-10 = union-comm ｛ 1 ｝ ｛ 0 ｝

ex-sub : Γ ⊢ q [ α ]
ex-sub =
  sub Γ q
      ( ｛ 1 ｝ ⋃ ｛ 0 ｝ )
      α
      swap-10
      ex-mp

assume-p : (extend ∅Γ 0 p) ⊢ p [ ∅ ⋃ ｛ 0 ｝ ]
assume-p = hyp (extend ∅Γ 0 p) p 0 refl

ex-⇒I : ∅Γ ⊢ (p ⇒ p) [ ∅ ]
ex-⇒I =
  ⇒I ∅Γ p p ∅ 0
    refl
    refl
    assume-p

record _⊢R_[_] (Δ : Ctx) (A : Form) (σ : Subscript) : Set where
  field
    deduction : Δ ⊢ A [ σ ]
    all-used  : ∀ k B → Δ k ≡ just B → σ k ≡ true

ex-rel : Γ ⊢R q [ ｛ 1 ｝ ⋃ ｛ 0 ｝ ]
ex-rel = record
  { deduction = ex-mp
  ; all-used  = λ { zero B _ → refl
                  ; (suc zero) B _ → refl
                  ; (suc (suc k)) B () }
  }
